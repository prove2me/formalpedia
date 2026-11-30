-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lemma_A3_over_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:09.384235+00:00
-- url     : https://prove2.me/submissions/55ab88ba-644a-41ac-8e42-d83e2c356e04

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_7e.hex_c6.Thm_Formalism_MainNotions_LemmaBAlt_support_degrees_map_subset
import Theorems.hex_65.hex_1a.Thm_Formalism_MainNotions_LemmaBAlt_le_valuation_iff_support_degrees
import Theorems.hex_69.hex_3f.Thm_Formalism_MainNotions_LemmaBAlt_lambda_le_iff_support_degrees
import Theorems.hex_2b.hex_ae.Thm_Formalism_MainNotions_LemmaBAlt_support_subset_of_mem_span_image
import Theorems.hex_09.hex_33.Thm_Formalism_MainNotions_LemmaBAlt_exists_linear_combination_words
import Theorems.hex_81.hex_90.Thm_Formalism_MainNotions_LemmaBAlt_mem_span_words_of_valuation_bounds
import Theorems.hex_72.hex_00.Thm_Formalism_MainNotions_LemmaBAlt_valuation_bounds_of_mem_span_words
import Theorems.hex_ee.hex_2b.Thm_Formalism_MainNotions_LemmaBAlt_valuation_bounds_iff_mem_span_words
import Theorems.hex_27.hex_af.Thm_Formalism_MainNotions_LemmaBAlt_map_linear_combination_words
import Theorems.hex_ff.hex_57.Thm_Formalism_MainNotions_LemmaBAlt_map_mem_polynomials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hW : WordValuationBounds) (hV : ValuationsAdditive D) (h17 : PathBasisOverRing D) (h18 : FirstLettersLowerSet D) [NeZero n]
    (O : Type) [CommRing O] [IsDomain O] (th M : Fin N → ℤ) : A3at O N n LL B th M := by
  refine (valuation_bounds_iff_mem_span_words LL B O th M).2 fun G => ⟨fun h => ?_, fun h => valuation_bounds_of_mem_span_words LL B D hW h17 O th M h⟩
  obtain ⟨l, rfl⟩ := exists_linear_combination_words LL B D h17 O h.1
  have hK := mem_span_words_of_valuation_bounds LL B D hV h17 h18 (KK O) th M (map_mem_polynomials B (algebraMap O (KK O)) h.1) (fun i => by
    have hi := h.2 i
    rw [le_valuation_iff_support_degrees, lambda_le_iff_support_degrees] at hi ⊢
    exact ⟨fun k hk => hi.1 k (support_degrees_map_subset _ _ _ _ _ hk), fun k hk => hi.2 k (support_degrees_map_subset _ _ _ _ _ hk)⟩)
  rw [map_linear_combination_words] at hK
  have hs := support_subset_of_mem_span_image (h17 (KK O) N n LL B).1 _ _ hK
  rw [Finsupp.support_mapRange_of_injective _ _ (IsFractionRing.injective O (KK O))] at hs
  exact (Finsupp.mem_span_image_iff_linearCombination O).2 ⟨l, (Finsupp.mem_supported O _).2 hs, rfl⟩
end Formalism.MainNotions.LemmaBAlt
