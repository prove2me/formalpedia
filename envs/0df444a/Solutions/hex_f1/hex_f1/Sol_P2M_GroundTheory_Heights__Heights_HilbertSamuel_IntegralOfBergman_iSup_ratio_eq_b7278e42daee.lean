-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_iSup_ratio_eq_b7278e42daee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:13.043053+00:00
-- url     : https://prove2.me/submissions/e37575c6-0263-40d4-8863-4b58d9a6f724

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralOfBergman
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralOfBergman
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (ℓ : E →ₗ[ℂ] ℂ) (w : ℝ) (hw : 0 ≤ w) :
    ⨆ s : E, ‖ℓ s‖ ^ 2 * w / ‖s‖ ^ 2 = (∑ a, ‖ℓ (b a)‖ ^ 2) * w := by
  set S := ∑ a, ‖ℓ (b a)‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
  have hle : ∀ s : E, ‖ℓ s‖ ^ 2 ≤ ‖s‖ ^ 2 * S := by
    intro s
    have hs : ℓ s = ∑ a, ⟪b a, s⟫_ℂ * ℓ (b a) := by
      conv_lhs => rw [← b.sum_repr' s]
      simp [map_sum, map_smul]
    have h1 : ‖ℓ s‖ ≤ ∑ a, ‖⟪b a, s⟫_ℂ‖ * ‖ℓ (b a)‖ := by
      rw [hs]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    have h2 : (∑ a, ‖⟪b a, s⟫_ℂ‖ * ‖ℓ (b a)‖) ^ 2 ≤ (∑ a, ‖⟪b a, s⟫_ℂ‖ ^ 2) * S :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [b.sum_sq_norm_inner_right] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hbound : ∀ s : E, ‖ℓ s‖ ^ 2 * w / ‖s‖ ^ 2 ≤ S * w := by
    intro s
    rcases eq_or_ne ‖s‖ 0 with h | h
    · simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      positivity
    · rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (hle s) hw
      nlinarith
  set s0 : E := ∑ a, conj (ℓ (b a)) • b a with hs0
  have hc : ∀ a, ⟪b a, s0⟫_ℂ = conj (ℓ (b a)) := fun a =>
    b.orthonormal.inner_right_fintype (fun a => conj (ℓ (b a))) a
  have hn : ‖s0‖ ^ 2 = S := by
    rw [← b.sum_sq_norm_inner_right]
    simp only [hc, RCLike.norm_conj]
    exact hSdef.symm
  have hl : ℓ s0 = (S : ℂ) := by
    rw [hs0, map_sum, hSdef, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, Complex.conj_mul', Complex.ofReal_pow]
  apply le_antisymm (ciSup_le hbound)
  refine le_ciSup_of_le ⟨S * w, Set.forall_mem_range.2 hbound⟩ s0 (le_of_eq ?_)
  rw [hl, hn, Complex.norm_real, Real.norm_of_nonneg hS]
  rcases eq_or_ne S 0 with h | h
  · simp [h]
  · field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralOfBergman
