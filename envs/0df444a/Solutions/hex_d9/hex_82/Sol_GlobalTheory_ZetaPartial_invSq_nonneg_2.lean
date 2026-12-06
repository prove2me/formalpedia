-- Prove2me | solution 2 for GlobalTheory.ZetaPartial.invSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:13.089553+00:00
-- url     : https://prove2.me/submissions/23fa3f2d-f59d-4224-8ca1-603a1e79fdf1

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ZetaPartial
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : 0 ≤ invSq w := by unfold invSq; positivity
end GlobalTheory.ZetaPartial
