-- Prove2me | Theorems.hex_36.hex_55.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ptEntry_scaleBlocks
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.ptEntry_scaleBlocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:27:41.658843+00:00
-- url     : https://prove2.me/theorems/36551b00-84c6-5c5c-b330-52dd42137f17
-- title:
--   Frame Bound From Bessel Torus: pt Entry scale Blocks
-- statement:
--   The Frame Bound From Bessel Torus construction uses the pt Entry scale Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L42-L63

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.ptEntry_scaleBlocks (acc : ℕ) (bs : List (ℂ × ℕ)) (i j : ℕ)
    (h : acc + (bs.map Prod.snd).sum ≤ r + 1) :
    ptEntry (scaleBlocks κ τ r acc bs) i j =
      ((tF r κ τ (acc + i) * tF r κ τ (acc + j) : ℝ) : ℂ) * ptEntry bs i j := by sorry
