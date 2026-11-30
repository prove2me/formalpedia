-- Prove2me | Theorems.hex_20.hex_77.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expL
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.continuous_expL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:00.396231+00:00
-- url     : https://prove2.me/theorems/2077f611-5bc9-5565-b578-249262f0ed96
-- title:
--   Frame Bound From Bessel Torus: continuous exp L
-- statement:
--   The Frame Bound From Bessel Torus construction uses the continuous exp L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L241-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L241-L246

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.continuous_expL (S : Set (Mx k r)) : Continuous (expL S) := by sorry
