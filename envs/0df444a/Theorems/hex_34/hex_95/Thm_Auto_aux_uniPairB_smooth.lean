-- Prove2me | Theorems.hex_34.hex_95.Thm_Auto_aux_uniPairB_smooth
-- name    : Auto.aux_uniPairB_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:59.720159+00:00
-- url     : https://prove2.me/theorems/34958cce-f687-4697-a3de-fd7e04148bff
-- title:
--   Auto: aux uni Pair B smooth
-- statement:
--   The Auto construction uses the aux uni Pair B smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L504-L506
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L504-L506

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairB_smooth : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairB := by sorry
