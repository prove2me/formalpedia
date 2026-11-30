-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:38.349632+00:00
-- url     : https://prove2.me/submissions/0c69fff1-90c4-401c-b106-38725ccfa1d4

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
import Theorems.hex_14.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_mem_range_map_iff_368d3f4cf23c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
import Theorems.hex_19.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
import Theorems.hex_cd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9d.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_dehom_64a79d99dae7
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (j : Fin (D + 1)) {N : ℕ} {F : MvPolynomial (Fin (D + 1)) ℚ} (hF : F.IsHomogeneous N) (V : Subring ℚ)
    (hG : ∀ ν, (PullFormsGeneric.dehom j F).coeff ν ∈ V) (μ : Fin (D + 1) →₀ ℕ) : F.coeff μ ∈ V := by
  classical
  have hl := DehomCharpolyForms.ne_zero_of_generic hgen
  have hlj := hl j
  set H := rename Subtype.val (PullFormsGeneric.dehom j F) with hHdef
  set N2 := max N H.totalDegree with hN2
  have hHW : H ∈ (map V.subtype).range := by
    obtain ⟨G', hG'⟩ := (mem_range_map_iff V _).mpr hG
    exact ⟨rename Subtype.val G', by rw [map_rename, hG']⟩
  have hK : DehomCharpolyForms.homog j N2 H = X j ^ (N2 - N) * F := by
    have hF2 : (X j ^ (N2 - N) * F).IsHomogeneous N2 := by
      have := (isHomogeneous_X_pow (R := ℚ) j (N2 - N)).mul hF
      rwa [Nat.sub_add_cancel (le_max_left _ _)] at this
    refine sub_eq_zero.mp (hgen N2 _ ((DehomCharpolyForms.isHomogeneous_homog j N2 H).sub hF2) ?_)
    have hfun : (fun i => if h : i = j then (1 : Ω) else ((fun i => l i / l j) ∘ (Subtype.val : {i // i ≠ j} → Fin (D + 1))) ⟨i, h⟩) =
        fun i => l i / l j := by
      funext i
      split_ifs with h
      · subst h
        exact (div_self (hl _)).symm
      · rfl
    have hval : aeval (fun i => l i / l j) H = aeval (fun i => l i / l j) F := by
      rw [hHdef, aeval_rename, PullFormsGeneric.aeval_dehom, hfun]
    rw [map_sub, DehomCharpolyForms.aeval_homog l j hlj H (le_max_right _ _), hval,
      DehomCharpolyForms.aeval_div_of_isHomogeneous l j hF, map_mul, map_pow, aeval_X, sub_eq_zero]
    have : l j ^ N2 = l j ^ (N2 - N) * l j ^ N := by rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
    rw [this, inv_pow]
    field_simp
  have hKW : X j ^ (N2 - N) * F ∈ (map V.subtype).range := by
    rw [← hK, DehomCharpolyForms.homog]
    refine Subring.sum_mem _ fun e _ => Subring.mul_mem _ ⟨X j ^ (N2 - e), by simp⟩ ?_
    rw [mem_range_map_iff]
    intro ν
    rw [coeff_homogeneousComponent]
    split_ifs
    · exact (mem_range_map_iff V H).mp hHW ν
    · exact V.zero_mem
  have h1 : coeff (μ + Finsupp.single j (N2 - N)) (X j ^ (N2 - N) * F) = coeff μ F := by
    rw [X_pow_eq_monomial, mul_comm, coeff_mul_monomial, mul_one]
  rw [← h1]
  exact (mem_range_map_iff V _).mp hKW _
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral
