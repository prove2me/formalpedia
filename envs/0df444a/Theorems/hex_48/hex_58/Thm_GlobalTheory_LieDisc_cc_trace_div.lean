-- Prove2me | Theorems.hex_48.hex_58.Thm_GlobalTheory_LieDisc_cc_trace_div
-- name    : GlobalTheory.LieDisc.cc_trace_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:40.932318+00:00
-- url     : https://prove2.me/theorems/4858f689-032c-587b-9565-cb9153e96ccc
-- title:
--   Lie Disc: cc trace div
-- statement:
--   The Lie Disc construction uses the cc trace div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeDualIndex.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeDualIndex.lean#L36-L39

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_34.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointPropertiesStatement
import Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLatticeStatement
import Definitions.hex_39.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegralStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDualStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndLatticeTraceOneStatement
import Definitions.hex_61.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramifiedStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralTraceOneUnramifiedStatement
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.cc_trace_div {Z : Matrix (Fin r) (Fin r) E} (h : cc Z.trace = -Z.trace) :
    cc (Z.trace / r) = -(Z.trace / r) := by sorry
