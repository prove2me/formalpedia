-- Prove2me | Theorems.hex_41.hex_af.Thm_Auto_aux_uniPairK_smooth
-- name    : Auto.aux_uniPairK_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:31.22059+00:00
-- url     : https://prove2.me/theorems/41af4c01-7a28-4b4c-88c8-503a20d72a49
-- title:
--   Auto: aux uni Pair K smooth
-- statement:
--   The Auto construction uses the aux uni Pair K smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L318-L319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L318-L319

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

theorem Auto.aux_uniPairK_smooth : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairK := by sorry
