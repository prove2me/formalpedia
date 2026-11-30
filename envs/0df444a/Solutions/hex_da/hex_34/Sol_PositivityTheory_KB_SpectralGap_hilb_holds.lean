-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.hilb_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:53:36.939393+00:00
-- url     : https://prove2.me/submissions/d2f37073-0086-452d-be82-0635d0f82ed5

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
import Theorems.hex_57.hex_a0.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_mem_of_q
import Theorems.hex_c7.hex_cb.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_norm_split
import Theorems.hex_81.hex_7f.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_inner_q_self
import Theorems.hex_d9.hex_4e.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_symm
import Theorems.hex_d9.hex_37.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_pair_all
import Theorems.hex_19.hex_cf.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_three
import Theorems.hex_cd.hex_3b.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_range_bound
import Theorems.hex_f3.hex_44.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_closure_bound
import Theorems.hex_66.hex_a2.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open HilbertPairing
namespace PositivityTheory.KB.SpectralGap
theorem _root_.solution : Hilb := by
  intro H _ _ _ W₁ W₂ W₃ K₁₂ K₁₃ K₂₃ c1 c2 c3 c12 c13 c23 d12 d13 d23 a12 a13 a23 v hv hvp w hw
  have : CompleteSpace W₁ := c1.completeSpace_coe
  have : CompleteSpace W₂ := c2.completeSpace_coe
  have : CompleteSpace W₃ := c3.completeSpace_coe
  have : CompleteSpace K₁₂ := c12.completeSpace_coe
  have : CompleteSpace K₁₃ := c13.completeSpace_coe
  have : CompleteSpace K₂₃ := c23.completeSpace_coe
  have c123 : IsClosed ((W₁ ⊓ W₂ ⊓ W₃ : Submodule ℝ H) : Set H) := by
    rw [Submodule.coe_inf, Submodule.coe_inf]; exact (c1.inter c2).inter c3
  have : CompleteSpace ↥(W₁ ⊓ W₂ ⊓ W₃) := c123.completeSpace_coe
  let D : H →L[ℝ] H := (ContinuousLinearMap.id ℝ H - W₁.starProjection) +
    (ContinuousLinearMap.id ℝ H - W₂.starProjection) + (ContinuousLinearMap.id ℝ H - W₃.starProjection)
  have hD : ∀ x, D x = q W₁ x + q W₂ x + q W₃ x := fun x => by simp [D, q]
  have hself : ∀ x, ⟪D x, x⟫_ℝ = ‖q W₁ x‖ ^ 2 + ‖q W₂ x‖ ^ 2 + ‖q W₃ x‖ ^ 2 := by
    intro x
    rw [hD, inner_add_left, inner_add_left, inner_q_self, inner_q_self, inner_q_self]
  have hsym : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ := by
    intro x y
    rw [hD, hD, inner_add_left, inner_add_left, inner_add_right, inner_add_right, q_symm, q_symm,
      q_symm]
  have hpos : ∀ x, 0 ≤ ⟪D x, x⟫_ℝ := fun x => by rw [hself]; positivity
  have hsum : ∀ x, 3 / 5 * ⟪D x, x⟫_ℝ ≤ ‖D x‖ ^ 2 := by
    intro x
    have p12 := pair_all W₁ W₂ K₁₂ (d12.trans inf_le_left) (d12.trans inf_le_right) a12 x
    have p31 := pair_all W₃ W₁ K₁₃ (d13.trans inf_le_right) (d13.trans inf_le_left) a13 x
    have p32 := pair_all W₃ W₂ K₂₃ (d23.trans inf_le_right) (d23.trans inf_le_left) a23 x
    rw [hself, hD, three]
    linarith
  have hker : ∀ u, ⟪D u, u⟫_ℝ = 0 → u ∈ W₁ ⊓ W₂ ⊓ W₃ := by
    intro u hu
    rw [hself] at hu
    have z1 : ‖q W₁ u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q W₁ u‖, sq_nonneg ‖q W₂ u‖, sq_nonneg ‖q W₃ u‖]
    have z2 : ‖q W₂ u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q W₁ u‖, sq_nonneg ‖q W₂ u‖, sq_nonneg ‖q W₃ u‖]
    have z3 : ‖q W₃ u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q W₁ u‖, sq_nonneg ‖q W₂ u‖, sq_nonneg ‖q W₃ u‖]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero] at z1 z2 z3
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨mem_of_q W₁ z1, mem_of_q W₂ z2⟩, mem_of_q W₃ z3⟩
  have hcl : ∀ z ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ, 3 / 5 * ‖z‖ ^ 2 ≤ ‖q W₁ z‖ ^ 2 + ‖q W₂ z‖ ^ 2 + ‖q W₃ z‖ ^ 2 := by
    intro z hz
    rw [← hself]
    exact closure_bound D _ hker (range_bound D hsym hpos hsum) z hz
  have hPw := (W₁ ⊓ W₂ ⊓ W₃).starProjection_apply_mem w
  have hle : W₁ ⊓ W₂ ⊓ W₃ ≤ W₁ ⊓ W₃ := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hw' : q (W₁ ⊓ W₂ ⊓ W₃) w ∈ W₁ ⊓ W₃ := Submodule.sub_mem _ hw (hle hPw)
  have hw'p : q (W₁ ⊓ W₂ ⊓ W₃) w ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hvw : ⟪v, w⟫_ℝ = ⟪v, q (W₁ ⊓ W₂ ⊓ W₃) w⟫_ℝ := by
    have h0 : ⟪v, (W₁ ⊓ W₂ ⊓ W₃).starProjection w⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).1 hvp _ hPw
    simp only [q, inner_sub_right, h0, sub_zero]
  have hnw : ‖q (W₁ ⊓ W₂ ⊓ W₃) w‖ ≤ ‖w‖ := by
    have := norm_split (W₁ ⊓ W₂ ⊓ W₃) w
    nlinarith [norm_nonneg (q (W₁ ⊓ W₂ ⊓ W₃) w), norm_nonneg w,
      sq_nonneg ‖(W₁ ⊓ W₂ ⊓ W₃).starProjection w‖]
  have u1 := upper W₁ W₂ W₃ hcl v _ hv hvp hw' hw'p
  have u2 := upper W₁ W₂ W₃ hcl v _ hv hvp (Submodule.neg_mem _ hw') (Submodule.neg_mem _ hw'p)
  rw [inner_neg_right, norm_neg] at u2
  have hm := mul_le_mul_of_nonneg_left hnw (norm_nonneg v)
  rw [hvw, abs_le]
  constructor <;> nlinarith [hm]
end PositivityTheory.KB.SpectralGap
