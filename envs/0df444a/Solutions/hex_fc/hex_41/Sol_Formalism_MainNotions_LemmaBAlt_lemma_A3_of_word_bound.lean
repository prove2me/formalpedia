-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lemma_A3_of_word_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:07.986247+00:00
-- url     : https://prove2.me/submissions/31ab0e82-1279-4d27-8a00-11d604c22ecf

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_46.hex_c8.Thm_Formalism_MainNotions_LemmaBAlt_lemma_A3_over_field
import Theorems.hex_c3.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_lemma_A3_over_domain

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
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hW : WordValuationBounds) (hV : ValuationLemmaField D) (hB : AdmB D) : DefiniteRankOne D := by
  have h17 : PathBasisOverRing D := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h18 : FirstLettersLowerSet D := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro p _ O _ _ _ _ N n _ LL B th M
  exact ⟨lemma_A3_over_domain LL B D hW hV.1 h17 h18 O th M, lemma_A3_over_field LL B D hW hV.1 h17 h18 (FF O) th M⟩
end Formalism.MainNotions.LemmaBAlt
