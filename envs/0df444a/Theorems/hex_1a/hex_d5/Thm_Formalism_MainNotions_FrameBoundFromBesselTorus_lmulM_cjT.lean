-- Prove2me | Theorems.hex_1a.hex_d5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_lmulM_cjT
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.lmulM_cjT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:02.516279+00:00
-- url     : https://prove2.me/theorems/1ad5ee67-c7fe-58a2-8932-57cdead0985c
-- title:
--   Frame Bound From Bessel Torus: lmul M cj T
-- statement:
--   The Frame Bound From Bessel Torus construction uses the lmul M cj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L72-L76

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.lmulM_cjT (hκ : 0 < κ) (hτ : 0 < τ) (s : Mx k r) (x : Mt k r) :
    lmulM s (cjT k r κ τ x) = cjT k r κ τ (lmulM (cjI k r κ τ s) x) := by sorry
