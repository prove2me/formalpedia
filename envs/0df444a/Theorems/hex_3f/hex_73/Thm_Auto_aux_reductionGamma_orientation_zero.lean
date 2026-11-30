-- Prove2me | Theorems.hex_3f.hex_73.Thm_Auto_aux_reductionGamma_orientation_zero
-- name    : Auto.aux_reductionGamma_orientation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:09.540136+00:00
-- url     : https://prove2.me/theorems/3f739aa8-eee1-5d67-b8a1-26860830891b
-- title:
--   Auto: aux reduction Gamma orientation zero
-- statement:
--   The first geometric coordinate has the bracket orientation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6328-L6335
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6328-L6335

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

theorem Auto.aux_reductionGamma_orientation_zero {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).orientation (0 : Fin 2) = w.bracket.orientation b := by sorry
