-- Prove2me | solution 1 for GlobalTheory.T.fully_split_primes_density_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:33.315997+00:00
-- url     : https://prove2.me/submissions/a4d4c1b9-4380-4f73-a1f6-51796f731737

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
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], IsGalois ℚ E → ∀ T : Finset (HeightOneSpectrum (𝓞 F)), NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∉ T ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SplitsFully E (w.under (𝓞 F))} 1 := by
  first | exact @GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully | exact GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully | (intros; apply GlobalTheory.DensitySplit.hasDirichletDensity_splitsFully <;> assumption)
