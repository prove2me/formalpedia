-- Prove2me | Theorems.hex_2a.hex_3d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_det_sBigL
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.det_sBigL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:46.000318+00:00
-- url     : https://prove2.me/theorems/2a3da326-0bd5-5555-913e-d058a1f98ede
-- title:
--   Frame Bound From Bessel Torus: det s Big L
-- statement:
--   The Frame Bound From Bessel Torus construction uses the det s Big L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L33-L38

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.det_sBigL : LinearMap.det (sBigL r κ τ) = jacBig r κ τ := by sorry
