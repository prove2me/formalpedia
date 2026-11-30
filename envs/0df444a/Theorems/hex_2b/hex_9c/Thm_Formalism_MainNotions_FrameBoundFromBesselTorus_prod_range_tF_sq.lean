-- Prove2me | Theorems.hex_2b.hex_9c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_range_tF_sq
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.prod_range_tF_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:27:26.933942+00:00
-- url     : https://prove2.me/theorems/2b9cb61c-d41a-5ae1-9e56-c92f221a90d2
-- title:
--   Frame Bound From Bessel Torus: prod range t F sq
-- statement:
--   The Frame Bound From Bessel Torus construction uses the prod range t F sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L77-L80

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.prod_range_tF_sq (l : ℕ) :
    ∏ a ∈ range l, tF r κ τ a ^ 2 = τ ^ (2 * l) * κ ^ (∑ a ∈ range l, (r - a) * 2) := by sorry
