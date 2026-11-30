-- Prove2me | Theorems.hex_24.hex_cb.Thm_Auto_aux_uniPairTrig_u_iteratedDeriv_norm_le
-- name    : Auto.aux_uniPairTrig.u_iteratedDeriv_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:02.695108+00:00
-- url     : https://prove2.me/theorems/24cb948f-5b6d-5720-bf53-c969ef0ceaf7
-- title:
--   aux uni Pair Trig: u iterated Deriv norm le
-- statement:
--   The aux uni Pair Trig construction uses the u iterated Deriv norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L717-L728
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L717-L728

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

theorem Auto.aux_uniPairTrig.u_iteratedDeriv_norm_le {H : ℝ → ℝ} (q : ℕ) (hq : 0 < q) (C : ℝ)
    (hH : ∀ x, ‖iteratedDeriv q H x‖ ≤ C) (x : ℝ) :
    ‖iteratedDeriv q (u H) x‖ ≤ (8 / 5 : ℝ) * C := by sorry
