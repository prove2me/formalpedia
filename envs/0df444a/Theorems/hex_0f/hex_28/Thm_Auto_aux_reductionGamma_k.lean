-- Prove2me | Theorems.hex_0f.hex_28.Thm_Auto_aux_reductionGamma_k
-- name    : Auto.aux_reductionGamma_k
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:39.872375+00:00
-- url     : https://prove2.me/theorems/0f2803db-13ec-5b36-b4ee-1d03336ce1a9
-- title:
--   Auto: aux reduction Gamma k
-- statement:
--   The geometric data used in the reduction has exactly two coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6533-L6536
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6533-L6536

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

theorem Auto.aux_reductionGamma_k {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).k = 2 := by sorry

attribute [defeq] Auto.aux_reductionGamma_k
