-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.pair_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:02.891946+00:00
-- url     : https://prove2.me/submissions/9ead9eca-3df9-483a-91fb-fa2790031717

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
import Theorems.hex_77.hex_51.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_add
import Theorems.hex_25.hex_1b.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_of_mem
import Theorems.hex_f0.hex_11.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_split
import Theorems.hex_81.hex_7f.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_inner_q_self
import Theorems.hex_92.hex_78.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_pair_pos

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (Wa Wb K : Submodule ℝ H) [Wa.HasOrthogonalProjection] [Wb.HasOrthogonalProjection]
    [K.HasOrthogonalProjection] (hKa : K ≤ Wa) (hKb : K ≤ Wb)
    (hang : ∀ u ∈ Wa, u ∈ Kᗮ → ∀ u' ∈ Wb, |⟪u, u'⟫_ℝ| ≤ 1 / 5 * (‖u‖ * ‖u'‖)) (x : H) :
    4 / 5 * (‖q Wa x‖ ^ 2 + ‖q Wb x‖ ^ 2) ≤ ‖q Wa x + q Wb x‖ ^ 2 := by
  have hx : x = K.starProjection x + q K x := split K x
  have hk := K.starProjection_apply_mem x
  have hy : q K x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  set y := q K x
  have ea : q Wa x = q Wa y := by
    conv_lhs => rw [hx]
    rw [q_add, q_of_mem Wa (hKa hk), zero_add]
  have eb : q Wb x = q Wb y := by
    conv_lhs => rw [hx]
    rw [q_add, q_of_mem Wb (hKb hk), zero_add]
  rw [ea, eb]
  have hp := pair_pos Wa Wb K hKa hang y hy
  have hT : ⟪q Wa y + q Wb y, y⟫_ℝ = ‖q Wa y‖ ^ 2 + ‖q Wb y‖ ^ 2 := by
    rw [inner_add_left, inner_q_self, inner_q_self]
  have h0 : 0 ≤ ‖(q Wa y + q Wb y) - (4 / 5 : ℝ) • y‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hT, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h0
  nlinarith [sq_nonneg ‖y‖]
end PositivityTheory.KB.SpectralGap.HilbertPairing
