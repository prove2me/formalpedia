-- Prove2me | Theorems.hex_18.hex_59.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ar1
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.ar1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:21.648402+00:00
-- url     : https://prove2.me/theorems/1859057c-c475-5f2f-ba8e-1afff0313515
-- title:
--   Frame Bound From Bessel Torus: ar1
-- statement:
--   The Frame Bound From Bessel Torus construction uses the ar1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L140-L143

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.ar1 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ * (a * c) * b = c := by sorry
