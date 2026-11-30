-- Prove2me | Theorems.hex_42.hex_74.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_measurable_lmulM
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.measurable_lmulM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:00.621036+00:00
-- url     : https://prove2.me/theorems/4274c8fd-2b6a-52b4-a616-e51f6e871d5d
-- title:
--   Frame Bound From Bessel Torus: measurable lmul M
-- statement:
--   The Frame Bound From Bessel Torus construction uses the measurable lmul M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L66-L70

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.measurable_lmulM (s : Mx k r) : Measurable (lmulM (k := k) (r := r) s) := by sorry
