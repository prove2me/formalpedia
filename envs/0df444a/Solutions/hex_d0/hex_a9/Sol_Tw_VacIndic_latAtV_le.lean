-- Prove2me | solution 1 for Tw.VacIndic.latAtV_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:10.170681+00:00
-- url     : https://prove2.me/submissions/36b49cfe-d438-44a6-99f5-3c583d501beb

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_63.hex_f1.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_bd.hex_91.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EventuallySelfDualLatticeIndicatorIsVacuum
import Theorems.hex_9f.hex_d0.Thm_Tw_VacIndic_incM_add
import Theorems.hex_7f.hex_9a.Thm_Tw_VacIndic_incM_neg
import Theorems.hex_11.hex_48.Thm_Tw_VacIndic_incM_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Filter Topology
open Tw Tw.VacIndic
open _root_.GlobalTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n d : ℕ}
namespace Tw.VacIndic
theorem _root_.solution (X : Spc F E n) (Y : Spc F E d) (G : Finset (Matrix (Fin n) (Fin d) E))
    (hG : ∀ x ∈ X.L, ∀ y ∈ Y.L, vecMulVec x y ∈ AddSubgroup.closure (G : Set _)) (v : HeightOneSpectrum (𝓞 F)) :
    latAtV X Y v ≤ AddSubgroup.closure {z | ∃ a : AF F, At (evFin F v) a ∧ evFin F v a ∈ v.adicCompletionIntegers F ∧
      ∃ g ∈ G, z = a • incM F g} := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro z ⟨a, ha, hai, x, hx, y, hy, rfl⟩
  suffices key : ∀ m ∈ AddSubgroup.closure (G : Set (Matrix (Fin n) (Fin d) E)), a • incM F m ∈ AddSubgroup.closure
      {z | ∃ a : AF F, At (evFin F v) a ∧ evFin F v a ∈ v.adicCompletionIntegers F ∧ ∃ g ∈ G, z = a • incM F g} from
    key _ (hG x hx y hy)
  intro m hm
  induction hm using AddSubgroup.closure_induction with
  | mem g hg => exact AddSubgroup.subset_closure ⟨a, ha, hai, g, hg, rfl⟩
  | zero => rw [incM_zero, smul_zero]; exact zero_mem _
  | add g g' _ _ h h' => rw [incM_add, smul_add]; exact add_mem h h'
  | neg g _ h => rw [incM_neg, smul_neg]; exact neg_mem h
end Tw.VacIndic
