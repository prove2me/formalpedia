-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.adL_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:00:00.851373+00:00
-- url     : https://prove2.me/submissions/0da930a1-316d-4174-8b56-1b327bcc3c1d

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_bd.hex_b4.Thm_GlobalTheory_CompanionTheory_GenCOUP_adL_apply
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne
import Theorems.hex_04.hex_81.Thm_CompanionTheory_D_LK_cre_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution {p q : Fin n} {x : Cn n V} {A : Finset (Pos n)} (h : adL p q x A ≠ 0) :
    ∃ i k, adC p q i k ≠ 0 ∧ k ∈ A ∧ i ∉ A.erase k ∧ x (insert i (A.erase k)) ≠ 0 := by
  rw [adL_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hi
  have h1 : adC p q i k ≠ 0 := fun e => hk (by rw [e, zero_smul])
  have h2 : cre k (ann i x) A ≠ 0 := fun e => hk (by rw [e, smul_zero])
  obtain ⟨h3, h4⟩ := cre_ne h2
  obtain ⟨h5, h6⟩ := ann_ne h4
  exact ⟨i, k, h1, h3, h5, h6⟩
end GlobalTheory.CompanionTheory.GenCOUP
