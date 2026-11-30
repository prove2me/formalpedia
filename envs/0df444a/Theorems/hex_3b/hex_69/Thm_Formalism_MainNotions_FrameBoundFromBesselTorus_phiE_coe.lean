-- Prove2me | Theorems.hex_3b.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_phiE_coe
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.phiE_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:59:00.374229+00:00
-- url     : https://prove2.me/theorems/3b6986b4-866d-54b9-903f-6170f70ff48f
-- title:
--   Frame Bound From Bessel Torus: phi E coe
-- statement:
--   The Frame Bound From Bessel Torus construction uses the phi E coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L44-L44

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.phiE_coe (hκ : 0 < κ) (hτ : 0 < τ) : ⇑(phiE (k := k) (r := r) hκ hτ) = phiP k r κ τ := by sorry
