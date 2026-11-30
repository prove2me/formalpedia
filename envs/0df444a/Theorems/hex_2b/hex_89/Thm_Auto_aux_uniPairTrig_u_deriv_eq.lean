-- Prove2me | Theorems.hex_2b.hex_89.Thm_Auto_aux_uniPairTrig_u_deriv_eq
-- name    : Auto.aux_uniPairTrig.u_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:36.909136+00:00
-- url     : https://prove2.me/theorems/2b89cbdb-cd88-5407-8ba3-69d7dc22fcfe
-- title:
--   aux uni Pair Trig: u deriv eq
-- statement:
--   The aux uni Pair Trig construction uses the u deriv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L742-L745
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L742-L745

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
open Auto.aux_uniPairTrig

theorem Auto.aux_uniPairTrig.u_deriv_eq {H : ℝ → ℝ} (_hH : ContDiff ℝ 1 H) (x : ℝ) :
    deriv (u H) x = -(Real.pi / 2) * iteratedDeriv 1 H x := by sorry
