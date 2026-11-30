-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Asm.germ_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:54.009295+00:00
-- url     : https://prove2.me/submissions/3768f6d6-d461-4d2c-9d2a-d5337c71e4a0

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Theorems.hex_2a.hex_07.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_decayAll_of_cls
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_5d.hex_df.Thm_Formalism_FourierDecayAlt_P_averaging_vanishes
import Theorems.hex_1b.hex_9d.Thm_Formalism_FourierDecayAlt_P_germ_expansion_top_level
import Theorems.hex_77.hex_08.Thm_Formalism_FourierDecayAlt_P_germ_leading_term_root_sum
import Theorems.hex_0d.hex_1e.Thm_Formalism_FourierDecayAlt_P_mem_rootSet_iff_pow_eq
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
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
namespace Formalism.FourierDecayAlt.P.PBJ.Asm
theorem _root_.solution (β : ℂ) (hβ : β ≠ 0) (p m : ℕ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ)
    (hdh : ∀ i, dh i ≠ 0) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Ψ : G.Mat (p + (m + 1 + 1)) → V) (hΨ : KCls Ψ)
    (hvan : ∀ t c : ℂ, t ≠ 0 → c ≠ 0 →
      G.OmBlock β (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) β σh dh Ψ) t c = 0)
    (t0 : ℂ) (ht0 : t0 ≠ 0) :
    G.OmLong β (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) β σh dh Ψ) t0 = 0 := by
  obtain ⟨C₁, C₂, hUG⟩ := Formalism.FourierDecayAlt.P.germ_expansion_top_level
  set Nr : ℝ := ((p + (m + 1 + 1) : ℕ) : ℝ) with hNr
  have hN0 : 0 < 5 * Nr := by rw [hNr]; positivity
  set A : ℝ := (C₁ : ℝ) * ((m : ℝ) + 2) ^ 2 with hA
  set E : ℝ := 5 * Nr * (|A| + 2 * Nr ^ 2 + 1) with hEdef
  have hEq : E / (5 * Nr) = |A| + 2 * Nr ^ 2 + 1 := by
    have hNr0 : Nr ≠ 0 := by intro h0; rw [h0] at hN0; simp at hN0
    rw [hEdef]; field_simp
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hE : ∀ i ≤ C₂ * (m + 2) ^ 2, A ≤ (fun _ : ℕ => E) i / (5 * ((p + (m + 1 + 1) : ℕ) : ℝ)) ∧
      2 * ((p + (m + 1 + 1) : ℕ) : ℝ) ^ 2 < (fun _ : ℕ => E) i / (5 * ((p + (m + 1 + 1) : ℕ) : ℝ)) := by
    intro i _
    simp only
    rw [← hNr, hEq]
    constructor
    · have := le_abs_self A; nlinarith [sq_nonneg Nr]
    · have := abs_nonneg A; linarith
  set Dd : ℂ := (-1) ^ (m + 3) * t0 ^ (m + 2) with hDd
  have hDd0 : Dd ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ht0)
  have hK0 : (0 : ℂ) ∉ ({Dd} : Set ℂ) := fun h => hDd0 (Set.mem_singleton_iff.1 h).symm
  obtain ⟨Cst, hC⟩ := hUG p m β hβ σh dh hdh (fun _ => E) A le_rfl hE {Dd} isCompact_singleton hK0
  obtain ⟨K, hK⟩ := decayAll_of_cls Ψ hΨ (C₂ * (m + 2) ^ 2) E hE0
  set Φ := U.PhiTop (p := p) (s := m + 1 + 1) β σh dh Ψ with hΦ
  have hz0 : t0 ^ (m + 2) = (-1) ^ (m + 3) * Dd := by
    rw [hDd, ← mul_assoc, ← pow_add]
    have : ((-1 : ℂ)) ^ (m + 3 + (m + 3)) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [this, one_mul]

  have hbound : ∀ x : ℂ, x ≠ 0 → ‖G.mainTerm β m (fun _ => 1) Φ x⁻¹ Dd‖ ≤ Cst * K * ‖x‖⁻¹ := by
    intro x hx
    have ht : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hct : Dd / x⁻¹ ^ (m + 1) * x⁻¹ ^ (m + 1) = Dd := div_mul_cancel₀ _ (pow_ne_zero _ ht)
    have hc : Dd / x⁻¹ ^ (m + 1) ≠ 0 := div_ne_zero hDd0 (pow_ne_zero _ ht)
    have hb := hC V Ψ K hK x⁻¹ (Dd / x⁻¹ ^ (m + 1)) ht (by rw [hct]; exact Set.mem_singleton _)
    unfold G.remainder at hb
    rw [← hΦ, hvan _ _ ht hc, smul_zero, zero_sub, norm_neg, hct, norm_inv] at hb
    exact hb

  have hs : 0 < m + 2 := by omega
  have hm2 : ((m : ℂ) + 2) ≠ 0 := by
    have h : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h]; exact_mod_cast (by omega : m + 2 ≠ 0)
  set R := G.rootSet (m + 2) ((-1) ^ (m + 3) * Dd) with hRdef
  have hz₀ : t0 ∈ R := (Formalism.FourierDecayAlt.P.mem_rootSet_iff_pow_eq hs).2 hz0
  let e : Fin R.card ≃ R := R.equivFin.symm
  let w : Fin R.card → ℂ := fun i => ((m : ℂ) + 2) * (e i : ℂ)
  have hw : Function.Injective w := by
    intro i j hij
    have h1 : (e i : ℂ) = (e j : ℂ) := mul_left_cancel₀ hm2 hij
    exact e.injective (Subtype.ext h1)
  set κ : ℂ := ((m : ℂ) + 2)⁻¹ * ((‖t0‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) with hκ
  have hκne : κ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero hm2) ?_
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 ht0)
  have hκpos : 0 < ‖κ‖ := norm_pos_iff.2 hκne
  have havg := Formalism.FourierDecayAlt.P.averaging_vanishes β hβ V (normSeminorm ℂ V) R.card w
    (fun i => G.OmLong β (m + 1) Φ (e i)) (‖κ‖⁻¹ * (Cst * K)) 1 hw (by
      intro x hx
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx
      have hx0 : x ≠ 0 := norm_pos_iff.1 hxpos
      have hb := hbound x hx0
      rw [Formalism.FourierDecayAlt.P.germ_leading_term_root_sum β m Φ x⁻¹ Dd t0 hz0, norm_smul] at hb
      have hsum : (∑ j : Fin R.card, G.psi β (w j * x) • G.OmLong β (m + 1) Φ (e j)) =
          ∑ z ∈ R, G.psi β (((m : ℂ) + 2) * z / x⁻¹) • G.OmLong β (m + 1) Φ z := by
        rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [w, div_inv_eq_mul]
      simp only [coe_normSeminorm]
      rw [hsum]
      have h3 : ‖∑ z ∈ R, G.psi β (((m : ℂ) + 2) * z / x⁻¹) • G.OmLong β (m + 1) Φ z‖ ≤
          ‖κ‖⁻¹ * (Cst * K * ‖x‖⁻¹) := by
        rw [le_inv_mul_iff₀ hκpos]; exact hb
      refine le_trans h3 (le_of_eq ?_)
      rw [div_eq_mul_inv]; ring)
  have h0 := havg (e.symm ⟨t0, hz₀⟩)
  simp only [coe_normSeminorm, Equiv.apply_symm_apply, norm_eq_zero] at h0
  exact h0
end Formalism.FourierDecayAlt.P.PBJ.Asm
