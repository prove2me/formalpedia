-- Prove2me | solution 1 for FairSelling.MixedGood.mixed_not_pure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:52:33.382804+00:00
-- url     : https://prove2.me/submissions/5e4c6cc9-dde7-49c2-9ab4-a7ccab891eef

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
import Theorems.hex_90.hex_2e.Thm_FairSelling_MixedGood_mixedTPS_one_ge
import Theorems.hex_c7.hex_9d.Thm_FairSelling_ChargeTPS_CStage_toStage_bundle
import Theorems.hex_71.hex_30.Thm_FairSelling_ChargeTPS_CStage_toStage_cash
import Theorems.hex_f8.hex_8f.Thm_FairSelling_ChargeTPS_CStage_toStage_served
import Theorems.hex_98.hex_ca.Thm_FairSelling_PhaseTPS_PStage_toCStage_bank
import Theorems.hex_bc.hex_d4.Thm_FairSelling_PhaseTPS_PStage_toCStage_bundle
import Theorems.hex_63.hex_39.Thm_FairSelling_PhaseTPS_PStage_toCStage_cash
import Theorems.hex_ab.hex_22.Thm_FairSelling_PhaseTPS_PStage_toCStage_resv
import Theorems.hex_a2.hex_db.Thm_FairSelling_PhaseTPS_PStage_toCStage_served
import Theorems.hex_d5.hex_ea.Thm_FairSelling_restrictVal_mem
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_bundle
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_cash
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_served
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_bank
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_bundle
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_cash
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_resv
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_served
attribute [local simp] FairSelling.restrictVal_mem



set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
namespace FairSelling.MixedGood
theorem _root_.solution (g : Fin 3) : ¬ PhaseTPS.PureGood mv mp (∅ : Finset (Fin 2)) g := by
  intro h
  have h1 := h 1 (by simp)
  have hT := mixedTPS_one_ge
  unfold ChargeTPS.saleLoss trunc at h1
  have hmvpos : 6 ≤ mv 1 g := by fin_cases g <;> norm_num [mv]
  have hmp4 : mp g ≤ 4 := by fin_cases g <;> norm_num [mp]
  have h2 : (6 : ℝ) ≤ min (mv 1 g) (TPS 2 (mv 1) mp) := le_min hmvpos (by linarith)
  have h3 : (6 : ℝ) ≤ max (mp g) (min (mv 1 g) (TPS 2 (mv 1) mp)) :=
    le_trans h2 (le_max_right _ _)
  linarith
end FairSelling.MixedGood
