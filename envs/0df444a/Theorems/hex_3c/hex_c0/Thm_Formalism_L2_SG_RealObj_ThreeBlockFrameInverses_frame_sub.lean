-- Prove2me | Theorems.hex_3c.hex_c0.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_frame_sub
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.frame_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:29.814147+00:00
-- url     : https://prove2.me/theorems/3cc0439b-56e0-5536-a7de-c26c8cd7b858
-- title:
--   Three Block Frame Inverses: frame sub
-- statement:
--   The Three Block Frame Inverses construction uses the frame sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L68-L71

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.frame_sub (Φ : Matrix (Fin n) ι ℂ) (K : Matrix ι (Fin n) ℂ) (M : Matrix ι ι ℂ) (hKΦ : K * Φ = 1) :
    (1 + Φ * (M - 1) * K - 1) * Φ * K = 1 + Φ * (M - 1) * K - 1 := by sorry
