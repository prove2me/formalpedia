-- Prove2me | Theorems.hex_11.hex_6e.Thm_Auto_aux_reductionBracket_zero_majorant
-- name    : Auto.aux_reductionBracket_zero_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:20.648639+00:00
-- url     : https://prove2.me/theorems/116e06a3-f4b7-5965-8b93-98a24741288c
-- title:
--   Auto: aux reduction Bracket zero majorant
-- statement:
--   The analytic tagged-slot majorant at height zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4619-L4687
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4619-L4687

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

theorem Auto.aux_reductionBracket_zero_majorant {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D 0 j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(0 : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j v := by sorry
