-- Prove2me | Theorems.hex_1f.hex_16.Thm_Auto_aux_inductPositiveTerms_memKernelSequence_const_mul_nonneg
-- name    : Auto.aux_inductPositiveTerms.memKernelSequence_const_mul_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:20.890265+00:00
-- url     : https://prove2.me/theorems/1f16c615-432e-50cf-a7b9-af65ad651213
-- title:
--   aux induct Positive Terms: mem Kernel Sequence const mul nonneg
-- statement:
--   The aux induct Positive Terms construction uses the mem Kernel Sequence const mul nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1527-L1531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1527-L1531

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.memKernelSequence_const_mul_nonneg {r : ℕ}
    (M : KernelSequence r) (hM : MemKernelSequence r M) (c : ℝ) (hc : 0 ≤ c) :
    MemKernelSequence r (fun j y => c * M j y) := by sorry
