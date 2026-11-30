-- Prove2me | Theorems.hex_24.hex_36.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_delta_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.delta_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:08.636805+00:00
-- url     : https://prove2.me/theorems/2436fbe4-78d7-4b48-8aae-3a66e6d8fd23
-- title:
--   Frame Bound From Bessel Torus: delta iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the delta iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L111-L115

import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
import Definitions.hex_15.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DMiMulVecApply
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.delta_iff {s y : ℂ} {i j : Fin (2 * r + k + 1)} (hs : s ≠ 0) (h1 : i = j → s = 1) :
    (s * y = if i = j then 1 else 0) ↔ (y = if i = j then 1 else 0) := by sorry
