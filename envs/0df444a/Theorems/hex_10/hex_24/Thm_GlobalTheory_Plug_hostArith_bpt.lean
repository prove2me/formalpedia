-- Prove2me | Theorems.hex_10.hex_24.Thm_GlobalTheory_Plug_hostArith_bpt
-- name    : GlobalTheory.Plug.hostArith_bpt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:32:15.114019+00:00
-- url     : https://prove2.me/theorems/10244494-8abc-5ab6-a4f5-6b07194c3845
-- title:
--   Plug: host Arith bpt
-- statement:
--   The Plug construction uses the host Arith bpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EventuallyConstructedPointHostSizeNumerical.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EventuallyConstructedPointHostSizeNumerical.lean#L17-L17

import Mathlib
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeZBaseOfPowLeN
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostSzOfSizes
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Plug
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug

theorem GlobalTheory.Plug.hostArith_bpt {K : Ctx} (β : BPt K) : HostArith β.D.host := by sorry
