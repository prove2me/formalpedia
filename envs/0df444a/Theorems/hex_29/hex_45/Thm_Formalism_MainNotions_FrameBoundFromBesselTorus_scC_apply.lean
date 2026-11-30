-- Prove2me | Theorems.hex_29.hex_45.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scC_apply
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.scC_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:26.878203+00:00
-- url     : https://prove2.me/theorems/2945b2de-a0cd-5681-bdc5-9864c009ec6f
-- title:
--   Frame Bound From Bessel Torus: sc C apply
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sc C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L99-L101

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.scC_apply {P : Type*} [Fintype P] (lam : P → ℝ) (v : P → ℂ) (p : P) :
    scC lam v p = ((lam p : ℝ) : ℂ) * v p := by sorry
