-- Prove2me | solution 1 for GlobalTheory.SubKur.norm_pow_l_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:44.52944+00:00
-- url     : https://prove2.me/submissions/b02562c4-6826-474e-9c54-06d0e12d3b26

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_75.hex_e8.Thm_GlobalTheory_SubKur_norm_sum_le
import Theorems.hex_fb.hex_c9.Thm_GlobalTheory_SubKur_norm_pow_sub_pow_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.SubKur
theorem _root_.solution (l : ℕ) {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ ‖(l : K)‖) :
    ‖a ^ l - b ^ l‖ ≤ ‖(l : K)‖ * ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  gcongr
  have hsplit : ∑ i ∈ Finset.range l, a ^ i * b ^ (l - 1 - i) =
      ∑ i ∈ Finset.range l, (a ^ i - b ^ i) * b ^ (l - 1 - i) + (l : K) * b ^ (l - 1) := by
    have h1 : ∀ i ∈ Finset.range l, a ^ i * b ^ (l - 1 - i) = (a ^ i - b ^ i) * b ^ (l - 1 - i) + b ^ (l - 1) := by
      intro i hi
      have hi' : i + (l - 1 - i) = l - 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [sub_mul, ← pow_add, hi']
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine norm_sum_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖a ^ i - b ^ i‖ * ‖b‖ ^ (l - 1 - i) ≤ ‖a - b‖ * 1 := by
          gcongr
          · exact norm_pow_sub_pow_le ha hb i
          · exact pow_le_one₀ (norm_nonneg _) hb
      _ ≤ _ := by rw [mul_one]; exact hab
  · rw [norm_mul, norm_pow]
    calc ‖(l : K)‖ * ‖b‖ ^ (l - 1) ≤ ‖(l : K)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hb
      _ = _ := mul_one _
end GlobalTheory.SubKur
