-- Prove2me | Theorems.hex_1c.hex_9c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_tV_eI
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.tV_eI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:51.126732+00:00
-- url     : https://prove2.me/theorems/1c9c9c43-6c9f-476e-a3c4-ca725f207845
-- title:
--   Frame Bound From Bessel Torus: t V e I
-- statement:
--   The Frame Bound From Bessel Torus construction uses the t V e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L15-L16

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.tV_eI (a : Fin r) : tV k r κ τ (eI k r a) = tF r κ τ a.val := by sorry
