-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.haar_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:15.883154+00:00
-- url     : https://prove2.me/submissions/0a9c03fd-e548-449d-bd74-5196fb8d73b3

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_95.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_cont
import Theorems.hex_c4.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_mem
import Theorems.hex_ec.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_surj
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_lmulM
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ae.hex_68.Thm_Formalism_FourierDecayAlt_P_haar_measure_unique_up_to_scalar
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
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
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * ρ + k + 1) → ℂ) (Z : Fin (2 * r + k + 1) → ℂ)
    (hZ : D.castV h (liftVec k o ρ z) = Z) (μ : Measure (Mt k r)) (ν : Measure (Mt k ρ))
    (hμ : B.IsHaarOn (UWset k r Z) μ) (hν : B.IsHaarOn (UWset k ρ z) ν) (hμ1 : μ Set.univ = 1)
    (hν1 : ν Set.univ = 1) : μ = ν.map (levMt o ρ h) := by
  subst hZ
  have hm : Measurable (levMt (k := k) o ρ h) := (levMt_cont o ρ h).measurable
  have hcl := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r (D.castV h (liftVec k o ρ z))
  have hconc : (ν.map (levMt o ρ h)) (UWset k r (D.castV h (liftVec k o ρ z)))ᶜ = 0 := by
    have hms : @MeasurableSet (Mt k r) _ (UWset k r (D.castV h (liftVec k o ρ z))) :=
      IsClosed.measurableSet (α := Mt k r) hcl.closed
    rw [Measure.map_apply hm hms.compl]
    refine measure_mono_null (fun x hx => ?_) hν.conc
    intro hx'; exact hx (levMt_mem o ρ h z x hx')
  have hleft : ∀ a ∈ UWset k r (D.castV h (liftVec k o ρ z)),
      (ν.map (levMt o ρ h)).map (lmulM a) = ν.map (levMt o ρ h) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := levMt_surj o ρ h z a ha
    rw [Measure.map_map (B2x5.measurable_lmulM _) hm]
    have e : lmulM (D.castM h (ιLev k o ρ y)) ∘ levMt o ρ h = levMt o ρ h ∘ lmulM y := by
      funext x
      subst h
      simp only [Function.comp, levMt, lmulM, Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl, Equiv.apply_symm_apply]
      show ιLev k o ρ y * ιLev k o ρ (Matrix.of x) = ιLev k o ρ (y * Matrix.of x)
      rw [lev_mul]
    rw [e, ← Measure.map_map hm (B2x5.measurable_lmulM _), hν.left y hy]
  have hfin : ∀ K : Set (Mt k r), IsCompact K → (ν.map (levMt o ρ h)) K < ⊤ := by
    intro K _
    calc (ν.map (levMt o ρ h)) K ≤ (ν.map (levMt o ρ h)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hν1]
      _ < ⊤ := ENNReal.one_lt_top
  obtain ⟨c, hc⟩ := Formalism.FourierDecayAlt.P.haar_measure_unique_up_to_scalar k r _ μ (ν.map (levMt o ρ h)) hcl hμ hconc hleft hfin
  have h1 : (ν.map (levMt o ρ h)) Set.univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hν1]
  rw [hc, Measure.smul_apply, hμ1] at h1
  have hc1 : c = 1 := by
    have h2 : ((c : ENNReal)) = 1 := by simpa [ENNReal.smul_def] using h1
    exact_mod_cast h2
  rw [hc, hc1, one_smul]
end Formalism.FourierDecayAlt.P.PBM
