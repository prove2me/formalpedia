-- Prove2me | Theorems.hex_44.hex_fd.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_filter_lt
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.prod_filter_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:31:18.141542+00:00
-- url     : https://prove2.me/theorems/44fd58ae-9e4b-41d2-a6b2-087d9c786fae
-- title:
--   Frame Bound From Bessel Torus: prod filter lt
-- statement:
--   The Frame Bound From Bessel Torus construction uses the prod filter lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L71-L75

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.prod_filter_lt (f : ℕ → ℝ) (l : ℕ) (hl : l ≤ r + 1) :
    ∏ a : Fin (r + 1) with a.val < l, f a = ∏ a ∈ range l, f a := by sorry
