-- Prove2me | Theorems.hex_47.hex_42.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_deltaN_pos
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.deltaN_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:58:49.580831+00:00
-- url     : https://prove2.me/theorems/474218a3-e473-5ca4-b08d-771852029ad0
-- title:
--   Frame Bound From Bessel Torus: delta N pos
-- statement:
--   The Frame Bound From Bessel Torus construction uses the delta N pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L215-L217

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.deltaN_pos (hκ : 0 < κ) (hτ : 0 < τ) : 0 < deltaN k r κ τ := by sorry
