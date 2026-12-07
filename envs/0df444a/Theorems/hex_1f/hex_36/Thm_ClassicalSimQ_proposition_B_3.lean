-- Prove2me | Theorems.hex_1f.hex_36.Thm_ClassicalSimQ_proposition_B_3
-- name    : ClassicalSimQ.proposition_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:53.132963+00:00
-- url     : https://prove2.me/theorems/1f36417f-da75-584d-b7d3-dbe5b4eb43dc
-- title:
--   Proposition B.3 — $R_t$ acts on $H_\ell$ by the Jacobi multiplier $\phi_\ell(t)$
-- statement:
--   Let $X=\mathbb{CP}^3$ with the invariant probability measure $\sigma$, let $\eta_t$ be the fixed-fidelity measure and let $R_t$ be the averaging operator
--   $$
--   (R_tF)(x)=\int_X F(y)\,\eta_t(dy\mid x)=\mathbb E[F(Y_t)\mid X=x].
--   $$
--   For every $\ell\in\mathbb N$, every $F\in H_\ell$ (eigenvalue $-4\ell(\ell+3)$ of the Fubini–Study Laplacian) and every $0\le t<1$,
--   $$
--   R_tF=\phi_\ell(t)\,F,\qquad \phi_\ell(t)=\frac{P_\ell^{(2,0)}(2t-1)}{P_\ell^{(2,0)}(1)}.
--   $$
--   Equivalently, for every bounded measurable $G:X\to\mathbb C$,
--   $$
--   \int G(x)F(y)\,d\eta_t(x,y)=\phi_\ell(t)\int_X G(x)F(x)\,d\sigma(x).
--   $$
--
--   The multipliers diagonalise the whole family $(R_t)_{0\le t<1}$ and are the input of the slope analysis at $t=0$ in the proof of Lemma B.2.
--
--   Differences from the source:
--   - encoding: $R_tF=\phi_\ell(t)F$ for $R_t$ on $L^2(X)$ defined by the conditional distribution $\eta_t(dy\mid x)$ → $\int G(x)F(y)\,d\eta_t=\phi_\ell(t)\int G F\,d\sigma$ for every bounded measurable $G$; reason: by Eq. (111) $\langle G|R_tF\rangle=\int G(x)F(y)\,d\eta_t$; testing against all bounded measurable $G$ is equality in $L^2(\sigma)$, the space on which $R_t$ is defined
--   - encoding: $H_\ell\subset L^2(X)$, the eigenspace of the Laplace–Beltrami operator of the metric $\operatorname{Re}\langle v|w\rangle$ → functions whose lift to $\mathbb C^4\setminus\{0\}$ is $C^2$ with Euclidean Laplacian $-4\ell(\ell+3)f$ at unit vectors; reason: the Euclidean Laplacian of the scale-invariant lift is the Fubini–Study Laplacian (Riemannian submersion $S^7\to\mathbb{CP}^3$); eigenfunctions are smooth by elliptic regularity
--   - encoding: integral against $\eta_t$, the law of $(X,Y_t)$ (Eq. (77)) → integral over Haar $W\in U(4)$ of the integrand at $(X(W),Y_t(W))$; reason: change of variables for a push-forward measure; same value
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Proposition B.3, p. 22, Eqs. (123)-(124); R_t: Eqs. (107)-(111), p. 21

import Mathlib
import Definitions.hex_b1.hex_b7.Def_ClassicalSimQ_FixedFidelity
import Definitions.hex_c4.hex_24.Def_ClassicalSimQ_Eigenspace
import Definitions.hex_7c.hex_cd.Def_ClassicalSimQ_Jacobi

open MeasureTheory

namespace ClassicalSimQ

/-- **Proposition B.3** (multiplier formula; de Gois, Santos and Vieira, arXiv:2609.04182v1,
p. 22, Eqs. (123)–(124)). For every `ℓ`, every `F ∈ H_ℓ` and every `0 ≤ t < 1`,
`R_t F = ϕ_ℓ(t) F` with `ϕ_ℓ(t) = P_ℓ^{(2,0)}(2t − 1) / P_ℓ^{(2,0)}(1)`.

Here `R_t F(x) = ∫ F(y) η_t(dy | x)` (Eq. (107)) is stated through its defining pairing
`⟨G | R_t F⟩ = ∫ G(x) F(y) dη_t(x, y)` (Eq. (111)): for every bounded measurable `G`,
`∫ G(x) F(y) dη_t = ϕ_ℓ(t) ∫ G(x) F(x) dσ(x)`, i.e. `R_t F = ϕ_ℓ(t) F` in `L²(ℂP³, σ)`. Both
integrals are over Haar `W ∈ U(4)` with `x = X(W)`, `y = Y_t(W)` (the first marginal of `η_t`
is `σ`). -/
theorem proposition_B_3 (ℓ : ℕ) (F : Ray 4 → ℂ) (hF : F ∈ H ℓ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (G : Ray 4 → ℂ) (hG : Measurable G) (hGb : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) :
    ∫ W, G (Xray W) * F (Yray t W) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) =
      (phiMult ℓ t : ℂ) *
        ∫ W, G (Xray W) * F (Xray W) ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin 4)) := by sorry

end ClassicalSimQ
