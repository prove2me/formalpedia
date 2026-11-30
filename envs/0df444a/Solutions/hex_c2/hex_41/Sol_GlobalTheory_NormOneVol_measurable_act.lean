-- Prove2me | solution 1 for GlobalTheory.NormOneVol.measurable_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:23:29.670611+00:00
-- url     : https://prove2.me/submissions/81dfc282-9dec-4719-8bcc-500c33d3a955

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}
namespace GlobalTheory.NormOneVol
theorem _root_.solution (u : (𝓞 E)ˣ) : Measurable (act E u) := by
  unfold act; fun_prop
end GlobalTheory.NormOneVol
