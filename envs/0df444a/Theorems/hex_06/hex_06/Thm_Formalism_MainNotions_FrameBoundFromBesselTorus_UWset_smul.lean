-- Prove2me | Theorems.hex_06.hex_06.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_UWset_smul
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.UWset_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:28.283479+00:00
-- url     : https://prove2.me/theorems/06067b58-bd99-4a22-b7e5-580624dd0b14
-- title:
--   Frame Bound From Bessel Torus: UWset smul
-- statement:
--   The Frame Bound From Bessel Torus construction uses the UWset smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DMiMulVecApply.lean#L137-L142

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.UWset_smul {z : Fin (2 * r + k + 1) → ℂ} (hτ : 0 < τ) : UWset k r ((τ : ℂ) • z) = UWset k r z := by sorry
