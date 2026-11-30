-- Prove2me | Theorems.hex_2b.hex_79.Thm_GlobalTheory_FlagDim_finrank_host_div_two
-- name    : GlobalTheory.FlagDim.finrank_host_div_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:24.633028+00:00
-- url     : https://prove2.me/theorems/2b795721-e1d4-5db2-b1e8-7fc901c49a8b
-- title:
--   Flag Dim: finrank host div two
-- statement:
--   The Flag Dim construction uses the finrank host div two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FinrankHostDivTwo.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FinrankHostDivTwo.lean#L9-L16

import Mathlib
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.FlagDim

theorem GlobalTheory.FlagDim.finrank_host_div_two (D : D7) : Module.finrank ℚ D.host.E / 2 = D.R.f := by sorry
