-- Prove2me | Theorems.hex_3f.hex_6b.Thm_RenyiGapFreeGirth_theorem_4_7
-- name    : RenyiGapFreeGirth.theorem_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:40.803979+00:00
-- url     : https://prove2.me/theorems/3f6bf7e9-fc6b-505f-a2ae-23a8e45f641f
-- title:
--   Theorem 4.7 (Uniform positive-order certificate): $\inf_{p\in[p_0,\infty]}\Delta_p(\Phi_F;\Omega_n)\ge r/2+(16r-1)/16384$
-- statement:
--   Let $p_0>0$, $r\ge1$, $\theta=\min\{p_0,1/2\}$. Suppose a real orthogonal representation $\pi:G\to O(n)$ of (48) with (76) ($k=2048$, $\gamma=8$, $K=2^{15}$, $D=K^r$) satisfies (62). Let $F$ be real symmetric with $0\preceq F\preceq I_n$, and assume (54) with $C=C_r$, $B=B_r$ (77). If some $\delta>0$ satisfies
--   $$(D+1)\tau_n(I_n-F^2)\le\delta,\qquad D^2\delta\le2^{-16},\qquad\delta^\theta\le2^{-(r+16)},\qquad(78)$$
--   then $\Delta_p(\Phi_F;\Omega_n)\ge\frac r2+\frac{16r-1}{16384}$ for every $p\in[p_0,\infty]$, i.e. $\inf_{p\in[p_0,\infty]}\Delta_p(\Phi_F;\Omega_n)\ge\frac r2+\frac{16r-1}{16384}>\frac r2$ (79).
--
--   Differences from the source:
--   - encoding: orders p ∈ [p_0, ∞] with ∞ included → p : WithTop ℝ with ⊤ = ∞ and (p_0 : WithTop ℝ) ≤ p; reason: same set of orders; H_∞ = −log of the largest eigenvalue = −log‖ρ‖ for a state
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: inf_{p∈[p_0,∞]} Δ_p ≥ c → ∀ p ∈ [p_0, ∞], c ≤ Δ_p, together with the strict inequality c > r/2; reason: an infimum is ≥ c exactly when every term is
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Theorem 4.7, p. 20

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Theorem 4.7 (Uniform positive-order certificate)**, arXiv:2610.06533v1, p. 20.
Let `p₀ > 0`, `r ≥ 1`, `θ = min{p₀, 1/2}`. Suppose a real orthogonal representation
`π : G → O(n)` of (48) with (76) (`k = 2048`, `γ = 8`, `K = 2^15`, `D = K^r`) satisfies (62). Let `F`
be real symmetric with `0 ⪯ F ⪯ Iₙ`, and assume (54) with `C = C_r`, `B = B_r` (77). If some
`δ > 0` satisfies `(D + 1)τₙ(Iₙ − F²) ≤ δ`, `D²δ ≤ 2^{−16}`, `δ^θ ≤ 2^{−(r+16)}` (78), then
`inf_{p ∈ [p₀, ∞]} Δ_p(Φ_F; Ωₙ) ≥ r/2 + (16r − 1)/16384 > r/2` (79). -/
theorem theorem_4_7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r)
    (π : G 2048 8 r →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ)))
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (h54 : Compress (brOf π) F (Cr r) (Brr r))
    (δ : ℝ) (hδ : 0 < δ)
    (h78a : ((Fintype.card (Br 2048 8 r) : ℝ) + 1) * ntr (1 - F * F) ≤ δ)
    (h78b : (Fintype.card (Br 2048 8 r) : ℝ) ^ 2 * δ ≤ ((2 : ℝ) ^ 16)⁻¹)
    (h78c : δ ^ min p0 (1 / 2) ≤ ((2 : ℝ) ^ (r + 16))⁻¹) :
    (∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p →
        (r : ℝ) / 2 + (16 * r - 1) / 16384 ≤ gap (chanForm (brOf π) F) p) ∧
      (r : ℝ) / 2 < (r : ℝ) / 2 + (16 * r - 1) / 16384 := by sorry

end RenyiGapFreeGirth
