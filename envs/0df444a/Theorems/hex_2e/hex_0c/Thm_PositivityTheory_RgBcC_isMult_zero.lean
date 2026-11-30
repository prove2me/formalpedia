-- Prove2me | Theorems.hex_2e.hex_0c.Thm_PositivityTheory_RgBcC_isMult_zero
-- name    : PositivityTheory.RgBcC.isMult_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:17.220459+00:00
-- url     : https://prove2.me/theorems/2e0c721d-c8cb-4ae5-a28e-5ca50270f635
-- title:
--   Rg Bc C: is Mult zero
-- statement:
--   The Rg Bc C construction uses the is Mult zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/IsMultZero.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/IsMultZero.lean#L95-L96

import Definitions.hex_9c.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_IsInvOne
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] KMod.nacg KMod.ips KMod.fd
variable [MeasurableSpace (G n)] (μ : Measure (G n)) (E : KMod n)

theorem PositivityTheory.RgBcC.isMult_zero (T : ℝ) : IsMult μ E 0 0 T := by sorry
