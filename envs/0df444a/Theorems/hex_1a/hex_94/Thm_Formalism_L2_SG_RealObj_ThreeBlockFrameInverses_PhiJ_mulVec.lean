-- Prove2me | Theorems.hex_1a.hex_94.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_PhiJ_mulVec
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.PhiJ_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:28.581173+00:00
-- url     : https://prove2.me/theorems/1a9424c5-345d-59c6-aa96-2edc6af050b6
-- title:
--   Three Block Frame Inverses: Phi J mul Vec
-- statement:
--   The Three Block Frame Inverses construction uses the Phi J mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L345-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L345-L349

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
variable {n r : ℕ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.PhiJ_mulVec (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (y : Fin n → ℂ) :
    ((Phi e f z)ᴴ * Formalism.REAL.Jm ε) *ᵥ y = fun i => hJ ε (Sum.elim (fam e z) f i) y := by sorry
