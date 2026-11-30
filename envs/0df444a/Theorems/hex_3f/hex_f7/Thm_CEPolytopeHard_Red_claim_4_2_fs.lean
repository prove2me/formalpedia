-- Prove2me | Theorems.hex_3f.hex_f7.Thm_CEPolytopeHard_Red_claim_4_2_fs
-- name    : CEPolytopeHard.Red.claim_4_2_fs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:39.894233+00:00
-- url     : https://prove2.me/theorems/3ff78045-032f-54ec-b442-fb96b5362e33
-- title:
--   Claim 4.2 in fixed-set form: a fixed set of the multi-scale lift contains a $\delta$-fixed point
-- statement:
--   Let $f:[0,1]^d\to[0,1]^d$ be $L$-Lipschitz in the normalized norm $\|v\|_2=(\frac1d\sum_i v_i^2)^{1/2}$, with $L\ge1$, and let $0<\delta\le1$, $K\ge2$, and integers $r,b$ with
--   $$r\ \ge\ (1+\lceil\log_2K\rceil)\left\lceil\frac{128(L+1)^2}{\delta^2}\right\rceil,\qquad b\ge 2,\qquad b\ge \frac{2^{14}(L+1)^2}{\delta^3}.$$
--   Let $g:[0,1]^{dr}\to[0,1]^{dr}$ be the multi-scale lift $g(x)^{(\ell)}=(1-b^{-\ell})x^{(\ell)}+b^{-\ell}f(x^{(\ell)})$, $\ell=1,\dots,r$, and $\zeta=\delta/(16rb^r)$. Suppose points $X_1,\dots,X_k\in[0,1]^{dr}$ with $k\le K$, a stochastic matrix $P$ and a stationary distribution $\mu$ of $P$ satisfy the fixed-set condition
--   $$\sum_i\mu_i\Big\|X_i-\sum_jP_{ij}\,g(X_j)\Big\|_2\le\zeta .$$
--   Then there are $i$ with $\mu_i>0$ and a layer $\ell$ such that $\|f(X_i^{(\ell)})-X_i^{(\ell)}\|_2\le\delta$.
--
--   This is the quantitative statement of Section 3.2 (the support bound enters only logarithmically through the number of layers), used in the proofs of Theorems 1 and 4.
--
--   **Formalization Note** Layers are $0$-based in Lean ($\alpha_\ell=b^{-(\ell+1)}$), and $r$ may be any value at least the one in (12).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), Section 3.2, pp.15–18 (argument for Theorem 1), Claim 4.2 and (12), p.21

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_95.hex_67.Def_CEPolytopeHard_liftG

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Claim 4.2 in fixed-set form** (Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang,
*The Complexity of Correlated Equilibria Beyond Normal-Form Games*, arXiv:2605.17665, Section 3.2,
pp.15–18, and Claim 4.2, p.21: "If µ has support size at most K and satisfies
E[Q(x) − Q(g(x))] ≤ ζ for every convex 1-Lipschitz Q, then some x ∈ supp µ and ℓ ∈ [r] satisfy
‖f(x^{(ℓ)}) − x^{(ℓ)}‖₂ ≤ δ"; the argument of Section 3.2 works with an ε-fixed set, Definition 3.2).
Let `f : [0,1]^d → [0,1]^d` be `L`-Lipschitz (`L ≥ 1`) in the normalized norm, `0 < δ ≤ 1`, `K ≥ 2`,
`r ≥ (1 + ⌈log₂ K⌉)⌈128(L+1)²/δ²⌉` and `b ≥ max(2, 2^{14}(L+1)²/δ³)`. If points
`X_1, …, X_k ∈ [0,1]^{r×d}` (`k ≤ K`) with a stochastic matrix `P` and a stationary distribution `μ`
form a `ζ`-fixed set of the multi-scale lift `g = liftG b f`, `ζ = δ/(16 r b^r)`, then some point of
positive weight has a layer that is a `δ`-fixed point of `f`.
**Formalization Note** Layers are 0-based (`α_ℓ = b^{−(ℓ+1)}`); `r` may exceed the value of (12)
(the paper's choice is the least admissible one). -/
theorem claim_4_2_fs {d k r b K : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ∈ Set.Icc (0 : Fin d → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      nnorm (f x - f y) ≤ L * nnorm (x - y))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hK : 2 ≤ K) (hk : k ≤ K)
    (hr : (1 + Nat.clog 2 K) * ⌈128 * (L + 1) ^ 2 / δ ^ 2⌉₊ ≤ r)
    (hb2 : 2 ≤ b) (hb : 2 ^ 14 * (L + 1) ^ 2 / δ ^ 3 ≤ (b : ℝ))
    (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ) (hμ : IsStationary P μ)
    (X : Fin k → Fin r × Fin d → ℝ) (hX : ∀ i, X i ∈ Set.Icc (0 : Fin r × Fin d → ℝ) 1)
    (hfix : ∑ i, μ i * nnorm (X i - ∑ j, P i j • liftG b f (X j)) ≤ liftZeta r b δ) :
    ∃ i, 0 < μ i ∧ ∃ ℓ : Fin r, nnorm (f (layer (X i) ℓ) - layer (X i) ℓ) ≤ δ := by sorry

end CEPolytopeHard.Red
