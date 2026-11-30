-- Prove2me | Theorems.hex_06.hex_46.Thm_Auto_aux_integralFct_scale_band_mem
-- name    : Auto.aux_integralFct_scale_band_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:42.347272+00:00
-- url     : https://prove2.me/theorems/0646c5b1-ffba-4c28-a008-d703114fde76
-- title:
--   Auto: aux integral Fct scale band mem
-- statement:
--   The unit Fourier band, after a scale in `[1,2]`, lies in the band used by
--   `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1414-L1449
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1414-L1449

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_integralFct_scale_band_mem (s t x : ℝ) (hs : 0 < s)
    (ht : t ∈ Set.Icc 1 2)
    (h : s * t * x ∈ Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1) :
    x ∈ Set.Icc (-s⁻¹) (-(1 / 8 : ℝ) * s⁻¹) ∪
      Set.Icc ((1 / 8 : ℝ) * s⁻¹) s⁻¹ := by sorry
