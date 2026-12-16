-- Prove2me | Theorems.hex_44.hex_83.Thm_GlobalTheory_ShareOn_OneFrame_rmul_unit
-- name    : GlobalTheory.ShareOn.OneFrame.rmul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:40:00.138804+00:00
-- url     : https://prove2.me/theorems/44834c64-dc7e-5131-869a-409e334d82b5
-- title:
--   One Frame: rmul unit
-- statement:
--   The One Frame construction uses the rmul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransportIdentityOfMemComponentGroup.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransportIdentityOfMemComponentGroup.lean#L84-L87

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Definitions.hex_b5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityTransportsComponentToItself
import Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportIdentityOfMemComponentGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareOn.OneFrame.rmul_unit {Ψ : Finset (E →+* ℂ)} (x : Frame Ψ r) :
    rmul x ((fun _ => (1 : Matrix (Fin r) (Fin r) ℂ)) : Frame Ψ r) = x := by sorry
