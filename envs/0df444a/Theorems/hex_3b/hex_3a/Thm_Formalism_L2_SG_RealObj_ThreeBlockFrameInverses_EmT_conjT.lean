-- Prove2me | Theorems.hex_3b.hex_3a.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_conjT
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.EmT_conjT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:29.438574+00:00
-- url     : https://prove2.me/theorems/3b3adc1e-95e8-52ec-9f18-cc633aa87f3b
-- title:
--   Three Block Frame Inverses: Em T conj T
-- statement:
--   The Three Block Frame Inverses construction uses the Em T conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L127-L128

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
variable {r : ℕ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.EmT_conjT : ((Em r)ᵀ)ᴴ = Em r := by sorry
