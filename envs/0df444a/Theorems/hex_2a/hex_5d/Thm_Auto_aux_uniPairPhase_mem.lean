-- Prove2me | Theorems.hex_2a.hex_5d.Thm_Auto_aux_uniPairPhase_mem
-- name    : Auto.aux_uniPairPhase_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:11.778721+00:00
-- url     : https://prove2.me/theorems/2a5d837f-56e4-4316-92be-24d080c38bc0
-- title:
--   Auto: aux uni Pair Phase mem
-- statement:
--   The Auto construction uses the aux uni Pair Phase mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L508-L520
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L508-L520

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

theorem Auto.aux_uniPairPhase_mem (x : ℝ) :
    aux_uniPairPhase x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by sorry
