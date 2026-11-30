-- Prove2me | Theorems.hex_42.hex_39.Thm_P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6
-- name    : P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:16.316461+00:00
-- url     : https://prove2.me/theorems/4239a87e-5d29-567f-8414-b236cd34a881
-- title:
--   P2 M Formalism Main Notions Frame Bound From Bessel Torus sum range sub mul two  38754a6113a6: P2 M Formalism Main Notions Frame Bound From Bessel Torus sum range sub mul two  38754a6113a6
-- statement:
--   The P2 M Formalism Main Notions Frame Bound From Bessel Torus sum range sub mul two  38754a6113a6 construction uses the P2 M Formalism Main Notions Frame Bound From Bessel Torus sum range sub mul two  38754a6113a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L90-L93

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

theorem P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6 (r : ℕ) : ∑ a ∈ range r, (r - a) * 2 = r * (r + 1) := by sorry

alias «Formalism».«MainNotions».«FrameBoundFromBesselTorus».«sum_range_sub_mul_two'» := P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6
