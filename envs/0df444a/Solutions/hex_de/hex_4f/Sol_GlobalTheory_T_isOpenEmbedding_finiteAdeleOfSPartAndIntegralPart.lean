-- Prove2me | solution 1 for GlobalTheory.T.isOpenEmbedding_finiteAdeleOfSPartAndIntegralPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:24:49.094279+00:00
-- url     : https://prove2.me/submissions/3d5f61b2-c9c8-494f-b26e-e6c6caa3604e

import Mathlib
import Definitions.hex_50.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_e4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPartStatement
import Theorems.hex_4a.hex_53.Thm_GlobalTheory_ModuLR_isOpenEmbedding_jS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))), IsOpenEmbedding (jS F S) := by
  first | exact @GlobalTheory.ModuLR.isOpenEmbedding_jS | exact GlobalTheory.ModuLR.isOpenEmbedding_jS | (intros; apply GlobalTheory.ModuLR.isOpenEmbedding_jS <;> assumption)
end _root_.GlobalTheory.T
