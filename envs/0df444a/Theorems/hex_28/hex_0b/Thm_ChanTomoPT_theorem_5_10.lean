-- Prove2me | Theorems.hex_28.hex_0b.Thm_ChanTomoPT_theorem_5_10
-- name    : ChanTomoPT.theorem_5_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:56:38.167866+00:00
-- url     : https://prove2.me/theorems/280bb32f-fea3-5be6-b23a-3a697167cb1b
-- title:
--   Theorem 5.10 — a Section 5.3 packing net of size exp(κ²(rd2−d1)min{d1,rd2−d1}/3840001) with Choi distance ≥ κ^{3/2}ε/12800
-- statement:
--   Suppose $\varepsilon\le\kappa^{3/2}/25600$. There is a finite $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{r(d_2-\overline\chi)}\}$ (Eq. (114)) with $|N|\ge\exp(\kappa^2(rd_2-d_1)\min\{d_1,rd_2-d_1\}/3840001)$ such that $\frac1{d_1}\|C_{\mathcal E_x}-C_{\mathcal E_y}\|_1\ge\kappa^{3/2}\varepsilon/12800$ for $V_x\ne V_y\in N$.
--
--   Differences from the source:
--   - reading: the Section 5.3 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, r ≤ d1, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: finite subset N of {V_{ε,U}} → a Finset of matrices each equal to some V_{ε,U}; reason: Lean encoding
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 5.10, p. 54

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_94.hex_c2.Def_ChanTomoPT_Sec53

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 5.10** (arXiv:2604.17369v2, Theorem 5.10, p. 54). Suppose `ε ≤ κ^{3/2}/25600`. There
is a finite subset `N` of `{V_{ε,U} | U ∈ U_{r(d2−χ̄)}}` (Eq. (114)) with
`|N| ≥ exp(κ² (r d2 − d1) min{d1, r d2 − d1} / 3840001)` such that for all `V_x ≠ V_y ∈ N`, with
`E_x = tr_anc(V_x(·)V_x†)`, `E_y = tr_anc(V_y(·)V_y†)`,
`(1/d1) ‖C_{E_x} − C_{E_y}‖₁ ≥ κ^{3/2} ε / 12800`.

The §5.3 regime (`d2 > 1`, `d1 + r ≤ r d2`, `r ≤ d1`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `κ = min{(r d2 − d1)/d1, 1}`, `χ̲ = ⌊d1/r⌋`, `χ̄ = ⌈d1/r⌉`, `ζ = min{χ̲, d2 − χ̄}`; `Δ : H_A[1 : rζ] → H_B[χ̄+1 : d2] ⊗ H_anc` is any isometry (the page fixes an arbitrary one), and `U` ranges over `U_{r(d2−χ̄)}`. -/
theorem theorem_5_10 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2)
    (hrd : r ≤ d1) (h55 : 2 * r ≤ d1 * d2)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ) (hΔ : IsIsometry Δ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 25600) :
    ∃ N : Finset (Matrix (Fin d2 × Fin r) (Fin d1) ℂ),
      (∀ V ∈ N, ∃ U : Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ, V = V53 d1 d2 r ε Δ U) ∧
      Real.exp (kappa d1 d2 r ^ 2 * (((r * d2 : ℕ) : ℝ) - d1) * (min (d1 : ℝ) (((r * d2 : ℕ) : ℝ) - d1)) / 3840001) ≤ N.card ∧
      ∀ Vx ∈ N, ∀ Vy ∈ N, Vx ≠ Vy →
        kappa d1 d2 r ^ (3 / 2 : ℝ) / 12800 * ε ≤ choiDist (contract Vx) (contract Vy) := by sorry

end ChanTomoPT
