-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.unfold_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:15.246012+00:00
-- url     : https://prove2.me/submissions/9875efc6-5be6-4ca5-97ab-579f1a820c97

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_e0.hex_a9.Thm_Formalism_MainNotions_flipTwoThree_Hq_cont
import Theorems.hex_1c.hex_be.Thm_Formalism_MainNotions_flipTwoThree_dens_cont
import Theorems.hex_56.hex_4f.Thm_Formalism_MainNotions_flipTwoThree_dens_nonneg
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) (Th : (Gx D i → ℂ) → ℂ)
    (hA : T.Admis Th) (B : ℝ)
    (hB : ∀ u, Summable (fun y : T.La => Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ)))) ∧
      ∑' y : T.La, Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ))) ≤ B) (z : Gx D i → ℂ) :
    ∫⁻ w, ENNReal.ofReal (dens D i s Th (z + w) * Real.exp (-Real.pi * Hq D i s w)) ∂(dz D i s) ≤
      ENNReal.ofReal (B * T.l2Sq Th) := by
  have hcount : Countable T.La := by
    have h := (hB 0).1.countable_support
    have hs : Function.support (fun y : T.La => Real.exp (-Real.pi * Hq D i s (0 + (y : Gx D i → ℂ)))) = Set.univ :=
      Set.eq_univ_of_forall fun y => (Real.exp_pos _).ne'
    rw [hs] at h
    exact Set.countable_univ_iff.1 h
  have hdc := dens_cont D i s Th hA.1.continuous
  have hHc := Hq_cont D i s
  have hB0 : 0 ≤ B := le_trans (tsum_nonneg fun _ => (Real.exp_pos _).le) (hB 0).2
  obtain ⟨f, hf⟩ : ∃ f : (Gx D i → ℂ) → ENNReal, ∀ w,
      f w = ENNReal.ofReal (dens D i s Th w * Real.exp (-Real.pi * Hq D i s (w - z))) := ⟨_, fun _ => rfl⟩
  have e1 : (fun w => ENNReal.ofReal (dens D i s Th (z + w) * Real.exp (-Real.pi * Hq D i s w))) =
      fun w => f (z + w) := by
    funext w; rw [hf, add_sub_cancel_left]
  rw [e1, lintegral_add_left_eq_self f z, T.fund.lintegral_eq_tsum'' f]
  have e2 : ∀ (y : T.La) (x : Gx D i → ℂ), f (y +ᵥ x) =
      ENNReal.ofReal (dens D i s Th x) * ENNReal.ofReal (Real.exp (-Real.pi * Hq D i s ((x - z) + (y : Gx D i → ℂ)))) := by
    intro y x
    rw [hf, AddSubgroup.vadd_def, vadd_eq_add, add_comm (y : Gx D i → ℂ) x, hA.2.1 y y.2 x,
      ENNReal.ofReal_mul (dens_nonneg D i s Th x)]
    congr 3
    abel_nf
  simp only [e2]
  rw [← lintegral_tsum (fun y => by
    refine (Measurable.aemeasurable ?_)
    fun_prop)]
  have e3 : ∀ x, ∑' y : T.La, ENNReal.ofReal (dens D i s Th x) *
      ENNReal.ofReal (Real.exp (-Real.pi * Hq D i s ((x - z) + (y : Gx D i → ℂ)))) ≤
      ENNReal.ofReal B * ENNReal.ofReal (dens D i s Th x) := by
    intro x
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (hB (x - z)).1, mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB (x - z)).2) _
  refine le_trans (lintegral_mono e3) ?_
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul hB0]
  refine le_of_eq ?_
  congr 1
  unfold Torus.l2Sq
  exact (ofReal_integral_eq_lintegral_ofReal hA.2.2 (Filter.Eventually.of_forall fun x => dens_nonneg D i s Th x)).symm
end Formalism.MainNotions.flipTwoThree
