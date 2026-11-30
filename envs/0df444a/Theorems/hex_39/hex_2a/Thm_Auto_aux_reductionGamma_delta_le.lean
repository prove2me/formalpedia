-- Prove2me | Theorems.hex_39.hex_2a.Thm_Auto_aux_reductionGamma_delta_le
-- name    : Auto.aux_reductionGamma_delta_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:28.000576+00:00
-- url     : https://prove2.me/theorems/392a0270-8786-568a-b095-8c7ddb238169
-- title:
--   Auto: aux reduction Gamma delta le
-- statement:
--   The separation budget of the two-coordinate geometric data.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6431-L6466
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6431-L6466

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGamma_delta_le {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    geometricDelta (aux_reductionGamma hn D h w b hb m) ≤ 1 + 2 * (1 + h) + m 0 + m 1 := by sorry
