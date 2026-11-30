-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:20.841914+00:00
-- url     : https://prove2.me/submissions/e5a721f5-2555-4e79-be8b-94937550c053

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
theorem _root_.solution {W : Type} [TopologicalSpace W] {D : ℕ} (Om : LocPot W)
    (T : Fin (D + 1) → LocPot W) (a : ℕ) (ha : a < D + 1) :
    mixedForms Om T a = Fin.cons Om (restForms Om T a) ∘ Fin.cycleRange (⟨a, ha⟩ : Fin (D + 1)) := by
  funext i
  simp only [Function.comp_apply, mixedForms]
  rcases lt_trichotomy i ⟨a, ha⟩ with h | h | h
  · have hi : (i : ℕ) < a := h
    have hD : (i : ℕ) < D := by omega
    have hc : Fin.cycleRange (⟨a, ha⟩ : Fin (D + 1)) i = Fin.succ ⟨i, hD⟩ :=
      Fin.ext (by simp [Fin.coe_cycleRange_of_lt h])
    rw [hc, Fin.cons_succ, if_pos hi]
    simp only [restForms, if_pos hi]
    rfl
  · rw [h, Fin.cycleRange_self, Fin.cons_zero, if_neg (lt_irrefl a)]
  · have hi : a < (i : ℕ) := h
    have hne : i ≠ 0 := fun h0 => by rw [h0] at hi; exact Nat.not_lt_zero _ hi
    rw [Fin.cycleRange_of_gt h, if_neg (by omega)]
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hne
    rw [Fin.cons_succ]
    simp only [restForms]
    rw [if_neg]
    simp only [Fin.val_succ] at hi
    omega
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
