-- Prove2me | Theorems.hex_1c.hex_a3.Thm_Auto_aux_integralFctKernel_continuous
-- name    : Auto.aux_integralFctKernel_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:09.841594+00:00
-- url     : https://prove2.me/theorems/1ca3b4eb-a0b3-4d48-8640-30cac3eb39db
-- title:
--   Auto: aux integral Fct Kernel continuous
-- statement:
--   The Auto construction uses the aux integral Fct Kernel continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1771-L1793
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1771-L1793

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

theorem Auto.aux_integralFctKernel_continuous (psi : SchwartzMap ℝ ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x => psi x) u : ℂ)) := by sorry
