-- Prove2me | Theorems.hex_3b.hex_2e.Thm_ChanTomoPT_lemma_5_11
-- name    : ChanTomoPT.lemma_5_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:56:30.524501+00:00
-- url     : https://prove2.me/theorems/3b2ea09b-3700-5808-9b9d-86eb676b858d
-- title:
--   Lemma 5.11 — exp(κ³d1(rd2−d1)/3840001) unitaries with (1/d1)‖tr_anc(|V₀⟩⟩(⟨⟨U_xΔ|−⟨⟨U_yΔ|))‖₁ ≥ κ^{3/2}/12800
-- statement:
--   There is a finite $M\subseteq\mathbb U_{r(d_2-\overline\chi)}$ with $|M|\ge\exp(\kappa^3d_1(rd_2-d_1)/3840001)$ such that $\frac1{d_1}\|\operatorname{tr}_{anc}(|V_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))\|_1\ge\kappa^{3/2}/12800$ for $U_x\ne U_y\in M$.
--
--   Differences from the source:
--   - reading: the Section 5.3 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, r ≤ d1, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ κ^{3/2}/25600 (Theorem 5.10); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.11, p. 54

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_94.hex_c2.Def_ChanTomoPT_Sec53

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.11** (arXiv:2604.17369v2, Lemma 5.11, p. 54; inside the proof of Theorem 5.10,
carrying its `ε ≤ κ^{3/2}/25600`). There is a finite `M ⊆ U_{r(d2−χ̄)}` with
`|M| ≥ exp(κ³ d1 (r d2 − d1) / 3840001)` such that for all `U_x ≠ U_y ∈ M`
`(1/d1) ‖tr_anc(|V₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))‖₁ ≥ κ^{3/2} / 12800` (115).

The §5.3 regime (`d2 > 1`, `d1 + r ≤ r d2`, `r ≤ d1`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `κ = min{(r d2 − d1)/d1, 1}`, `χ̲ = ⌊d1/r⌋`, `χ̄ = ⌈d1/r⌉`, `ζ = min{χ̲, d2 − χ̄}`; `Δ : H_A[1 : rζ] → H_B[χ̄+1 : d2] ⊗ H_anc` is any isometry (the page fixes an arbitrary one), and `U` ranges over `U_{r(d2−χ̄)}`. -/
theorem lemma_5_11 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2)
    (hrd : r ≤ d1) (h55 : 2 * r ≤ d1 * d2)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ) (hΔ : IsIsometry Δ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 25600) :
    ∃ M : Finset (Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ),
      Real.exp (kappa d1 d2 r ^ 3 * d1 * (((r * d2 : ℕ) : ℝ) - d1) / 3840001) ≤ M.card ∧
      ∀ Ux ∈ M, ∀ Uy ∈ M, Ux ≠ Uy → kappa d1 d2 r ^ (3 / 2 : ℝ) / 12800 ≤
        WildeQIT.traceNorm (trAncDiff (V0_53 d1 d2 r ε) (UDelta53 d1 d2 r Δ Ux)
          (UDelta53 d1 d2 r Δ Uy)) / d1 := by sorry

end ChanTomoPT
