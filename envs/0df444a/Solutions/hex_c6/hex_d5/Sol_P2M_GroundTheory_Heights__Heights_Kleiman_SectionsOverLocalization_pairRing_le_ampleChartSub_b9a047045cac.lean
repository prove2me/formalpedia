-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:51:14.228862+00:00
-- url     : https://prove2.me/submissions/fb43e893-5d45-4b08-87eb-fe2495b45061

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_4e.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_pow_zero_sub_b7a88b6ce0bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) (i : Fin (N + 1))
    (I : Kleiman.Chart x') (hI : i' ∈ I.1) : pairRing S x' x i' i ≤ ampleChartSub x' x i I := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · refine ⟨0, ?_⟩
    rw [pow_zero, mul_one, Nat.mul_zero, TranslateEq.pow_zero_sub]
    exact Kleiman.chartRing_mono (Finset.singleton_subset_iff.mpr hI) (Kleiman.ratio hi' a).2
  · refine ⟨1, ?_⟩
    by_cases hi : x i = 0
    · change x a / x i * x i ^ 1 ∈ _
      rw [hi, div_zero, zero_mul]
      exact zero_mem _
    · change x a / x i * x i ^ 1 ∈ _
      rw [pow_one, div_mul_cancel₀ _ hi, Nat.mul_one]
      exact mem_pullSys_pow_one a I
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
