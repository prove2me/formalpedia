-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.stepDens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:23:52.018826+00:00
-- url     : https://prove2.me/submissions/dbf3935d-e2e4-44cc-ae34-57f2fb09f422

import Definitions.hex_47.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormSplit
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Theorems.hex_dd.hex_8c.Thm_Formalism_FourierDecayAlt_P5_HerA_adjLev_pres
import Theorems.hex_01.hex_ec.Thm_Formalism_FourierDecayAlt_P5_HerA_act_mem_pres
import Theorems.hex_ab.hex_5a.Thm_Formalism_FourierDecayAlt_P5_HerA_mul_mem_pres
import Theorems.hex_0c.hex_5a.Thm_Formalism_FourierDecayAlt_P5_HerA_star_mem_pres
import Theorems.hex_fc.hex_e2.Thm_Formalism_FourierDecayAlt_P5_HerA_form_eq_sum
import Theorems.hex_39.hex_ef.Thm_Formalism_FourierDecayAlt_P5_HerA_form_int
import Theorems.hex_6d.hex_35.Thm_Formalism_FourierDecayAlt_P5_HerA_sum_pairLev_star_mul
import Theorems.hex_94.hex_7f.Thm_Formalism_FourierDecayAlt_P5_HerA_form_split
import Theorems.hex_48.hex_3a.Thm_Formalism_FourierDecayAlt_P5_act_mul
import Theorems.hex_77.hex_7b.Thm_Formalism_FourierDecayAlt_P5_ae_complex_ne_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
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
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π')))
    (K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')) (l0 : ℕ)
    (U : Fin P.r → Submodule ℂ (RadSp P.k P.r z z' π π')) (hKU : ∀ l, K l.castSucc ≤ U l)
    (hI : ∀ l, IntLevOn μ l.castSucc (U l))
    (hSite : ∀ w : List (Letter ℂ S), WordOK P z z' π π' st l0 w → ∀ l : Fin P.r,
      star (bTl L l w) * RRi L st l.succ w * bTl L l w = RRi L st l.castSucc w)
    (hB : ∀ w : List (Letter ℂ S), WordOK P z z' π π' st l0 w → ∀ (l : Fin P.r) (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r),
      ∀ a b, bTl L l w a b ∈ adjLev μ l.castSucc (U l) (hI l) c hc)
    (hR : ∀ w : List (Letter ℂ S), WordOK P z z' π π' st l0 w → ∀ (l : Fin P.r) a b,
      RRi L st l.succ w a b ∈ presAlg (U l))
    (hPh : ∀ w : List (Letter ℂ S), WordOK P z z' π π' st l0 w → ∀ (l : Fin P.r) (x y : Ix S → RadSp P.k P.r z z' π π'),
      InK (K l.castSucc) x → InK (K l.castSucc) y → ∀ c ∈ OmX P.r,
      ∃ φ : ℂ → ℂ, Continuous φ ∧ (∀ t, t ≠ 0 → φ t = ph L st μ l w x y c t) ∧
        ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C * (1 + ‖t‖) ^ (-4 : ℤ)) :
    StepDens (S := S) P z z' π π' μ L st K l0 := by
  intro w hw l x y hx hy c hc
  obtain ⟨φ, hφc, hφe, hC⟩ := hPh w hw l x y hx hy c hc
  refine ⟨φ, hφc, hφe, hC, ?_⟩
  have h1 : ∫ t, φ t = ∫ t, ph L st μ l w x y c t := integral_congr_ae (ae_complex_ne_zero.mono fun t ht => hφe t ht)
  rw [h1]
  have hxU : ∀ a, x a ∈ U l := fun a => hKU l (hx a)
  have hyU : ∀ a, y a ∈ U l := fun a => hKU l (hy a)
  have hBm : ∀ a b, bTl L l w a b ∈ adjLev μ l.castSucc (U l) (hI l) c hc := hB w hw l c hc
  have hBp : ∀ a b, bTl L l w a b ∈ presAlg (U l) := fun a b => adjLev_pres (hBm a b)
  have hN : ∀ a b, (RRi L st l.succ w * bTl L l w) a b ∈ presAlg (U l) := mul_mem_pres _ _ (hR w hw l) hBp
  have hRR : RRi L st l.castSucc w = star (bTl L l w) * (RRi L st l.succ w * bTl L l w) := by
    rw [← hSite w hw l, mul_assoc]
  have hu : ∀ e, act (RRi L st l.succ w * bTl L l w) x e ∈ U l := act_mem_pres _ hN x hxU
  have hv : ∀ e, act (bTl L l w) y e ∈ U l := act_mem_pres _ hBp y hyU
  have hu0 : ∀ a, act (RRi L st l.castSucc w) x a ∈ U l := by
    rw [hRR]; exact act_mem_pres _ (mul_mem_pres _ _ (star_mem_pres _ hBp) hN) x hxU
  symm
  show form μ l.castSucc (act (RRi L st l.castSucc w) x) y c = _
  rw [form_eq_sum (hI l) hc _ _ hu0 hyU]
  simp only [hRR]
  rw [sum_pairLev_star_mul (hI l) hc _ _ hBm hN x y hxU hyU, ← form_eq_sum (hI l) hc _ _ hu hv,
    form_split μ l _ _ c (form_int (hI l) hc _ _ hu hv)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show _ = ((‖t‖ ^ (-2 : ℤ) : ℝ) : ℂ) * form μ l.succ (act (RRi L st l.succ w) (act (bTl L l w) x))
    (act (bTl L l w) y) (Function.update c l t)
  rw [act_mul]
end Formalism.FourierDecayAlt.P5.HerA
