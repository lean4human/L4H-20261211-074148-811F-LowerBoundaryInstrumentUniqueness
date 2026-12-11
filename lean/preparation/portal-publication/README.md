# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniqueness of the lower-arc joint instrument for a noisy sharp meter and a depolarizing channel

## Original statement

    For every pair of parameters on the lower boundary arc specified below, determine whether $\widetilde{\mathcal J}^{(t)}_-$ is the unique joint instrument for the noisy meter $Q_s$ and the depolarizing channel $I_t$. Determine also whether it is unique among Weyl-covariant joint instruments for the same pair.
    
    The registered proposition gives the pointwise characterization for both questions. In each class, every joint instrument agrees outcome by outcome with $\widetilde{\mathcal J}^{(t)}_-$ if and only if $d=2$ or $t=1$. The displayed instrument belongs to the Weyl-covariant class for every admissible pair on the arc.

## Source or original work

    Claudio Carmeli, Teiko Heinosaari and Alessandro Toigo, Postponing the choice: advantage of deferred measurements in quantum information processing, first arXiv version dated 27 February 2025. The final paragraph of section five at the top of page thirty-three asks about uniqueness of the lower-arc instrument given on page twenty-two.

## Definitions and assumptions

    Let $d\ge 2$ be an integer and let $(\varphi_x)_{x\in\mathbb Z_d}$ be any labeled orthonormal basis of $\mathbb C^d$. Write $Q(x)=|\varphi_x\rangle\langle\varphi_x|$ and let $I$ denote the identity matrix. The closed lower arc used here has parameters
    
    $$
    t\in[\tau_d,1],\qquad
    \tau_d=\begin{cases}-1/(d^2-1),&d=2,\\(d-2)/(2(d-1)),&d\ge 3,\end{cases}\qquad
    s=-\frac{2}{d^2}\left(1-t+\sqrt{(1-d^2)t^2+(d^2-2)t+1}\right).
    $$
    
    The meter and channel are
    
    $$
    Q_s(x)=sQ(x)+\frac{1-s}{d}I,\qquad I_t(\rho)=t\rho+\frac{1-t}{d}\operatorname{tr}(\rho)I .
    $$
    
    A joint instrument is a family $(J_x)_{x\in\mathbb Z_d}$ of completely positive complex-linear maps on $d\times d$ complex matrices satisfying the following identities for every outcome $x$ and every matrix $\rho$.
    
    $$
    \sum_{x\in\mathbb Z_d}J_x(\rho)=I_t(\rho),\qquad
    \operatorname{tr}(J_x(\rho))=\operatorname{tr}(\rho Q_s(x)).
    $$
    
    For the displayed instrument put
    
    $$
    b=\sqrt{1-t},\qquad
    a=\frac{\sqrt{1+(d^2-1)t}-b}{d},\qquad
    A_x=\left(a+\frac{2b}{d}\right)I-bQ(x).
    $$
    
    Its outcome maps are
    
    $$
    \widetilde{\mathcal J}^{(t)}_-(x,\rho)=
    \frac{1}{d}\left[b^2\operatorname{tr}\bigl(\rho(I-Q(x))\bigr)Q(x)+A_x\rho A_x\right].
    $$
    
    Let $\omega=e^{2\pi i/d}$ and define the Weyl operators by $W(k,\ell)\varphi_z=\omega^{\ell z}\varphi_{k+z}$, with labels in $\mathbb Z_d$. A joint instrument is Weyl-covariant when the following holds for all $k,\ell,z\in\mathbb Z_d$ and all $\rho$.
    
    $$
    W(k,\ell)J_z(\rho)W(k,\ell)^*
    =J_{k+z}\bigl(W(k,\ell)\rho W(k,\ell)^*\bigr).
    $$
