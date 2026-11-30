-- Prove2me | Theorems.hex_15.hex_e2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ar2
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.ar2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:59.151444+00:00
-- url     : https://prove2.me/theorems/15e2339a-d667-507e-ad65-829152085987
-- title:
--   Frame Bound From Bessel Torus: ar2
-- statement:
--   The Frame Bound From Bessel Torus construction uses the ar2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L145-L147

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.ar2 {a b c : ℝ} (hb : b ≠ 0) : a * b * c * b⁻¹ = a * c := by sorry
