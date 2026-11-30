-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.nhat_eq_nhatV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:18:57.376278+00:00
-- url     : https://prove2.me/submissions/9a1ac032-bb82-4d32-ac31-d77e0acf5388

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Theorems.hex_f6.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBB_norm_psiL
import Theorems.hex_6e.hex_14.Thm_Formalism_FourierDecayAlt_P_PBB_continuous_psiL
import Theorems.hex_03.hex_89.Thm_Formalism_FourierDecayAlt_P_PBB_psiInf_eq_prod
import Theorems.hex_c6.hex_e1.Thm_Formalism_FourierDecayAlt_P_PBB_prod_dlB
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_20.hex_82.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_Qm_apply
import Theorems.hex_3b.hex_e7.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_Qm_mp
import Theorems.hex_7f.hex_28.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_integrable_of_decay
import Theorems.hex_8e.hex_46.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_ptSize_loc
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (hU : S6.Unram E) (hInt : KB.IntAll S)
    (ε : ℝ) (hε : 0 < ε) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ S.G.r + 1) (w : S.W) (Y : Finset (TB.Pt E))
    (hY : ∀ h ∈ Y, TB.level h = i - 1) (κ : TB.Pt E → TB.Pt E → ℂ) (l : E) :
    S.Nhat ε i w.1 Y κ l = KB.NhatV S ε i w Y κ (fun v => S.σ v l) := by
  have H : ∀ (v : Fin S.f) (h h' : Y), ∃ φ : ℂ → ℂ, Continuous φ ∧
      (∀ c : ℂ, c ≠ 0 → φ c = S.gramLoc v ε i (w.1 v) (C.loc (S.σ v) h ++ [(1, c)])
        (C.loc (S.σ v) h' ++ [(1, c)])) ∧
      (∃ Cφ : ℝ, ∀ c : ℂ, ‖φ c‖ ≤ Cφ * ((1 + ‖c‖) ^ 3)⁻¹) ∧
      ∫ c : ℂ, φ c = (KB.dlB S i 1 : ℂ) * S.gramLoc v ε (i - 1) (w.1 v) (C.loc (S.σ v) h)
        (C.loc (S.σ v) h') := by
    intro v h h'
    exact hInt v ε hε i hi1 hi2 w _ _ (by rw [Formalism.FourierDecayAlt.P.JCx1.needs.ptSize_loc]; exact hY h h.2)
      (by rw [Formalism.FourierDecayAlt.P.JCx1.needs.ptSize_loc]; exact hY h' h'.2)
  choose φ hφc hφe hφb hφi using H
  choose Cφ hCφ using hφb
  set ψ : Fin S.f → ℂ → ℂ := fun v c => KB.psiL S (S.σ v l) c with hψ
  set sz : ℂ := (C.Word.size S.P w.1 : ℂ) with hsz
  set Φ : (Fin S.f → ℂ) → ℂ := fun y =>
    (∑ h : Y, ∑ h' : Y, κ h h' * ∏ v, (φ v h h' (y v) * ψ v (y v))) / sz with hΦ
  have hint1 : ∀ v (h h' : Y), Integrable (fun c => φ v h h' c * ψ v c) := fun v h h' =>
    Formalism.FourierDecayAlt.P.JCx1.needs.integrable_of_decay ((hφc v h h').mul (continuous_psiL S _)) (Cφ := Cφ v h h')
      (fun c => by rw [norm_mul, norm_psiL, mul_one]; exact hCφ v h h' c)
  have hΦc : Continuous Φ := by
    apply Continuous.div_const
    exact continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun h' _ =>
      continuous_const.mul (continuous_finsetProd _ fun v _ =>
        ((hφc v h h').mul (continuous_psiL S _)).comp (continuous_apply v))
  have hN1 : ∀ c : J.CV E, (∀ v, c (S.pl v) ≠ 0) →
      S.N1 ε i w.1 Y κ c * S.psiInf l c = Φ (Formalism.FourierDecayAlt.P.JCx1.needs.Qm S c) := by
    intro c hc
    simp only [C.HidaSetting.N1, hΦ, Formalism.FourierDecayAlt.P.JCx1.needs.Qm_apply, psiInf_eq_prod, Finset.prod_mul_distrib]
    rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_coe_sort Y]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hφe v h h' _ (hc v)]
  have hae : (fun c => S.N1 ε i w.1 Y κ c * S.psiInf l c) =ᵐ[volume]
      fun c => Φ (Formalism.FourierDecayAlt.P.JCx1.needs.Qm S c) := by
    have hnull : volume (Formalism.FourierDecayAlt.P.JCx1.needs.Qm S ⁻¹' (⋃ v, {y : Fin S.f → ℂ | y v = 0})) = 0 := by
      rw [(Formalism.FourierDecayAlt.P.JCx1.needs.Qm_mp S).measure_preimage (MeasurableSet.iUnion fun v =>
        measurableSet_eq_fun (measurable_pi_apply v) measurable_const).nullMeasurableSet]
      exact measure_iUnion_null fun v => Measure.pi_hyperplane _ v 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with c hc
    apply hN1 c
    intro v hv
    exact hc (Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨v, by simp [Formalism.FourierDecayAlt.P.JCx1.needs.Qm_apply, hv]⟩))
  have hmap : ∫ c, Φ (Formalism.FourierDecayAlt.P.JCx1.needs.Qm S c) = ∫ y, Φ y := by
    conv_rhs => rw [← (Formalism.FourierDecayAlt.P.JCx1.needs.Qm_mp S).map_eq]
    rw [integral_map (Formalism.FourierDecayAlt.P.JCx1.needs.Qm_mp S).measurable.aemeasurable hΦc.aestronglyMeasurable]
  have hint : ∀ (h h' : Y), Integrable (fun y : Fin S.f → ℂ => ∏ v, (φ v h h' (y v) * ψ v (y v))) :=
    fun h h' => Integrable.fintype_prod (f := fun v c => φ v h h' c * ψ v c) (fun v => hint1 v h h')
  have hΦi : ∫ y, Φ y = (∑ h : Y, ∑ h' : Y, κ h h' * ∏ v, ∫ c, φ v h h' c * ψ v c) / sz := by
    simp only [hΦ]
    rw [integral_div, integral_finsetSum _ fun h _ =>
      integrable_finsetSum _ fun h' _ => (hint h h').const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_finsetSum _ fun h' _ => (hint h h').const_mul _]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (f := fun v c => φ v h h' c * ψ v c)]
  have hne : ∀ᵐ c : ℂ, c ∉ ({0} : Set ℂ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have hB1 : ∀ v (h h' : Y), KB.hatB S v ε i 1 (w.1 v) (S.σ v l) (C.loc (S.σ v) h) (C.loc (S.σ v) h') =
      (KB.dlB S i 1 : ℂ)⁻¹ * ((∫ c, φ v h h' c * ψ v c) / (S.sizeAt v (w.1 v) : ℂ)) := by
    intro v h h'
    unfold KB.hatB KB.gN
    rw [show i + 1 - 1 = i by omega, ← integral_div]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hne] with c hc
    rw [hφe v h h' c (by simpa using hc)]
    simp only [hψ]
    ring
  have hcv := prod_dlB S hg hU i
  have hrd := Formalism.FourierDecayAlt.P.Jx4.rd_pos E
  have hdl0 : KB.dlB S i 1 ≠ 0 := by
    unfold KB.dlB D.deG
    have hg' : (0 : ℝ) < (S.g : ℝ) := by exact_mod_cast hg
    positivity
  have eR : KB.NhatV S ε i w Y κ (fun v => S.σ v l) = ∑ h : Y, ∑ h' : Y, κ h h' *
      ∏ v, ((KB.dlB S i 1 : ℂ)⁻¹ * ((∫ c, φ v h h' c * ψ v c) / (S.sizeAt v (w.1 v) : ℂ))) := by
    unfold KB.NhatV
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [hB1]
  unfold C.HidaSetting.Nhat
  rw [eR, integral_congr_ae hae, hmap, hΦi, ← hcv, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_inv_distrib, Complex.ofReal_prod]
  have hsz' : ∏ v, (S.sizeAt v (w.1 v) : ℂ) = sz := by
    simp only [hsz, C.Word.size, C.HidaSetting.sizeAt, Complex.ofReal_prod]
  rw [hsz']
  ring
end Formalism.FourierDecayAlt.P.PBB
