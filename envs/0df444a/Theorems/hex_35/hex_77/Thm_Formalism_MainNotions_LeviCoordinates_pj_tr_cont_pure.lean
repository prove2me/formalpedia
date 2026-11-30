-- Prove2me | Theorems.hex_35.hex_77.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_cont_pure
-- name    : Formalism.MainNotions.LeviCoordinates.pj_tr_cont_pure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:46.938209+00:00
-- url     : https://prove2.me/theorems/35778143-1d04-5094-aa82-ef0b348ba43a
-- title:
--   Levi Coordinates: pj tr cont pure
-- statement:
--   The Levi Coordinates construction uses the pj tr cont pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjTrInnerPure.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjTrInnerPure.lean#L71-L98

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX

theorem Formalism.MainNotions.LeviCoordinates.pj_tr_cont_pure (x : ∀ v, X.H v) : Continuous fun g => X.σs g (X.tens x) := by sorry
