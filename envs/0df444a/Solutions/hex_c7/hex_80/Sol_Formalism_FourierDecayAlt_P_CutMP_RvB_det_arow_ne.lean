-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.det_arow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:04:45.286742+00:00
-- url     : https://prove2.me/submissions/ea997bca-dc2a-48f4-8244-21df3ae7d2d0

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_3b.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_det_prop
import Theorems.hex_bc.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_colsV_strictMono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (c : Fin r → ℂ) (J : Fin (r + k) → Fin (2 * r + k + 1)) (hJ : StrictMono J) (t : Fin (k + 1))
    (hne : J ≠ colsV k r t) : (Arow c J t).det = 0 := by
  by_cases hA : ∃ j : Fin (r + k), (J j).val < r
  · obtain ⟨j, hj⟩ := hA
    have hJj : ∀ h, J ⟨r + 1 + j.val - r - 1, h⟩ = J j := fun h => congrArg J (Fin.ext (by show r + 1 + j.val - r - 1 = j.val; omega))
    refine det_prop (p := ⟨(J j).val, by omega⟩) (p' := ⟨r + 1 + j.val, by omega⟩)
      (by simp only [ne_eq, Fin.ext_iff]; omega) (c ⟨(J j).val, hj⟩) ?_
    funext q
    simp only [Arow, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, dif_pos hj,
      dif_neg (show ¬ (r + 1 + j.val < r) by omega), dif_neg (show ¬ (r + 1 + j.val = r) by omega), hJj]
    have : eI k r ⟨(J j).val, hj⟩ = J j := Fin.ext rfl
    rw [this]
    split_ifs <;> simp
  · push Not at hA
    by_cases hB : ∃ j, J j = wI k r t
    · obtain ⟨j, hj⟩ := hB
      have hJj : ∀ h, J ⟨r + 1 + j.val - r - 1, h⟩ = J j := fun h => congrArg J (Fin.ext (by show r + 1 + j.val - r - 1 = j.val; omega))
      refine Matrix.det_zero_of_row_eq (i := ⟨r, by omega⟩) (j := ⟨r + 1 + j.val, by omega⟩)
        (by simp only [ne_eq, Fin.ext_iff]; omega) ?_
      funext q
      simp only [Arow, Matrix.of_apply, dif_neg (show ¬ (r < r) by omega),
        dif_neg (show ¬ (r + 1 + j.val < r) by omega), dif_neg (show ¬ (r + 1 + j.val = r) by omega), hJj, hj]
      exact dif_pos trivial
    · push Not at hB
      exfalso
      apply hne
      have hsub : Finset.image J Finset.univ ⊆ Finset.image (colsV k r t) Finset.univ := by
        intro q hq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        have h1 := hA j
        have h2 : (J j).val ≠ r + t.val := fun h => hB j (Fin.ext (by simp [wI, h]))
        have hlt := (J j).isLt
        refine Finset.mem_image.2 ⟨⟨if (J j).val < r + t.val then (J j).val - r else (J j).val - r - 1, by
          have := t.isLt; split_ifs <;> omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        simp only [colsV]
        split_ifs <;> omega
      have hcard : (Finset.image (colsV k r t) Finset.univ).card ≤ (Finset.image J Finset.univ).card := by
        rw [Finset.card_image_of_injective _ hJ.injective,
          Finset.card_image_of_injective _ (colsV_strictMono t).injective]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hrange : Set.range J = Set.range (colsV k r t) := by
        have := congrArg (fun s : Finset (Fin (2 * r + k + 1)) => (s : Set (Fin (2 * r + k + 1)))) heq
        simpa [Finset.coe_image] using this
      exact (hJ.range_inj (colsV_strictMono t)).1 hrange
end Formalism.FourierDecayAlt.P.CutMP.RvB
