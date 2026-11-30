-- Prove2me | Theorems.hex_3e.hex_10.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_blockIdx_eq_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.blockIdx_eq_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:31:03.127156+00:00
-- url     : https://prove2.me/theorems/3e10c7af-8199-4857-bd6e-da89d43f53cf
-- title:
--   Frame Bound From Bessel Torus: block Idx eq iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the block Idx eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L149-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L149-L163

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.blockIdx_eq_iff : ∀ (bs : List (ℂ × ℕ)) (a b : ℕ), a < b →
    (blockIdx bs a = blockIdx bs b ↔ frStart bs b ≤ a)
  := by sorry
