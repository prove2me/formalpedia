-- Prove2me | Theorems.hex_40.hex_04.Thm_GlobalTheory_Amp_RootMove_measurable_rootCoords
-- name    : GlobalTheory.Amp.RootMove.measurable_rootCoords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:11.034693+00:00
-- url     : https://prove2.me/theorems/40041507-20f2-4bab-b9ec-b6269e3a17c6
-- title:
--   Root Move: measurable root Coords
-- statement:
--   The Root Move construction uses the measurable root Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureTransportDoubleCoset.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureTransportDoubleCoset.lean#L76-L83

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RootMove
variable {k r : ℕ}
open MeasureTheory Matrix
open scoped ENNReal
variable {k r : ℕ}

theorem GlobalTheory.Amp.RootMove.measurable_rootCoords (z : Fin (2 * r + k + 1) → ℂ) (p : _root_.Formalism.MainNotions.S.Point ℂ (r + 1)) :
    Measurable (_root_.Formalism.MainNotions.S.rootCoords k r z p) := by sorry
