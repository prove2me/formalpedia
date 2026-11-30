-- Prove2me | Theorems.hex_38.hex_60.Thm_Auto_aux_reductionDecay_sum
-- name    : Auto.aux_reductionDecay_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:03.266409+00:00
-- url     : https://prove2.me/theorems/3860d4f0-e534-4f6f-ac1c-7fc9f1e0e9ae
-- title:
--   Auto: aux reduction Decay sum
-- statement:
--   A square-moment summation bound for the dyadic Gaussian expansion
--   weights, including the needed loss in `h`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6542-L6777
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6542-L6777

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

theorem Auto.aux_reductionDecay_sum (h : ℕ) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ∧
    Real.rpow 2 (-((h : ℝ) / 12)) *
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (18 : ℕ) := by sorry
