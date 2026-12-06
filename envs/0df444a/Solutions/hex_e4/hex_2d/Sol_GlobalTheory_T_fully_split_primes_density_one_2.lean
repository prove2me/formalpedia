-- Prove2me | solution 2 for GlobalTheory.T.fully_split_primes_density_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:23:23.128663+00:00
-- url     : https://prove2.me/submissions/973b3215-6335-4ae5-99bf-8a23186e688c

import Mathlib
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_DensitySplit_hasDirichletDensity_splitsFully


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], IsGalois ℚ E → ∀ T : Finset (HeightOneSpectrum (𝓞 F)), NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∉ T ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SplitsFully E (w.under (𝓞 F))} 1 := by
  first | exact @GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully | exact GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully | (intros; apply GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully <;> assumption)
end _root_.GlobalTheory.T
