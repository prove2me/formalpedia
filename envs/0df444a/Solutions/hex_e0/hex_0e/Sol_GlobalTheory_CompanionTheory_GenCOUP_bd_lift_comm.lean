-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.bd_lift_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:55:30.433717+00:00
-- url     : https://prove2.me/submissions/6439e8bc-f8b6-4062-bebe-44b37333124c

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_22.hex_af.Thm_CompanionTheory_D_DSIC_lift_ann
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_73.hex_44.Thm_CompanionTheory_D_DSIC_lift_cre
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne
import Theorems.hex_35.hex_89.Thm_CompanionTheory_D_LK_bd_apply
import Theorems.hex_35.hex_65.Thm_CompanionTheory_D_LK_lift_ann
import Theorems.hex_e1.hex_86.Thm_CompanionTheory_D_LK_lift_cre
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_60.hex_df.Thm_GlobalTheory_CompanionTheory_CasselmanOsborne_bd_apply
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_CompanionTheory_HCdecomp_Red_congr
import Theorems.hex_be.hex_78.Thm_GlobalTheory_CompanionTheory_KoszulBd_lift_ann
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_CompanionTheory_KoszulBd_lift_cre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution (lev : Fin n → ℕ) (E : Fin n → Fin n → Module.End ℂ V) (T : Module.End ℂ V)
    (hT : ∀ i : Pos n, inU lev i → Commute (E i.1.1 i.1.2) T) {x : Cn n V} (hx : SuppIn (inU lev) x) :
    bd (allT n) E (lift n T x) = lift n T (bd (allT n) E x) := by
  funext A
  rw [lift_apply, bd_apply, bd_apply, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos rfl, if_pos rfl]
    by_cases hi : inU lev i
    · have e : ann i (lift n T x) A = T (ann i x A) := congrFun (lift_ann T i x).symm A
      rw [e]
      exact (LinearMap.congr_fun (hT i hi).eq _)
    · have e : ann i x A = 0 := by
        by_contra h0
        exact hi (hx _ (ann_ne h0).2 i (mem_insert_self _ _))
      have e' : ann i (lift n T x) A = 0 := by
        rw [show ann i (lift n T x) A = T (ann i x A) from congrFun (lift_ann T i x).symm A, e, map_zero]
      rw [e, e', map_zero, map_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← lift_ann, ← lift_ann, ← lift_cre]; rfl
    · exact (map_zero _).symm
end GlobalTheory.CompanionTheory.GenCOUP
