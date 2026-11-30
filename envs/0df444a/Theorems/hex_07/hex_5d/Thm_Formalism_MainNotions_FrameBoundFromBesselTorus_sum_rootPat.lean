-- Prove2me | Theorems.hex_07.hex_5d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_rootPat
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.sum_rootPat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:27:28.743406+00:00
-- url     : https://prove2.me/theorems/075d8147-5777-56d9-9d0d-ea85edde745d
-- title:
--   Frame Bound From Bessel Torus: sum root Pat
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sum root Pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L165-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L165-L186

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.sum_rootPat (g : ℕ → ℕ → ℕ) (γ : Point ℂ (r + 1)) :
    ∑ p ∈ rootPat γ, g p.1.val p.2.val = ∑ b ∈ range (r + 1), ∑ a ∈ Ico (frStart γ.1 b) b, g a b := by sorry
