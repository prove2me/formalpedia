-- Prove2me | Theorems.hex_08.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_wBig_pos
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.wBig_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:17:38.457159+00:00
-- url     : https://prove2.me/theorems/0869707b-e29b-5e20-90a0-d38bfeb5da48
-- title:
--   Frame Bound From Bessel Torus: w Big pos
-- statement:
--   The Frame Bound From Bessel Torus construction uses the w Big pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L43-L44

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.wBig_pos (hκ : 0 < κ) (hτ : 0 < τ) : 0 < wBig k r κ τ := by sorry
