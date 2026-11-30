-- Prove2me | Theorems.hex_00.hex_ba.Thm_Auto_mToK_terminalFibreIntegral_general
-- name    : Auto.mToK_terminalFibreIntegral_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:49:55.442137+00:00
-- url     : https://prove2.me/theorems/00ba7c5e-c837-5d02-acac-72ffcd583099
-- title:
--   Auto: m To K terminal Fibre Integral general
-- statement:
--   The Auto construction uses the m To K terminal Fibre Integral general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1642-L1651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1642-L1651

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.mToK_terminalFibreIntegral_general {k : ℕ} (hk : 1 ≤ k)
    (M : MKernel k) (hM : MemW0 M) (z : RealVector k × ℝ) :
    (∫ q : ℝ, mToK k hk M (z.1, z.2 - q)) =
      ∫ p : RealVector k, M (z.1 + p, p) := by sorry
