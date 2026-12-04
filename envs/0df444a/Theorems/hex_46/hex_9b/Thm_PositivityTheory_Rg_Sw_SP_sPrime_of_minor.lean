-- Prove2me | Theorems.hex_46.hex_9b.Thm_PositivityTheory_Rg_Sw_SP_sPrime_of_minor
-- name    : PositivityTheory.Rg.Sw.SP.sPrime_of_minor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:55:57.813564+00:00
-- url     : https://prove2.me/theorems/469b9dfb-602b-5179-a761-7be23ec0e206
-- title:
--   SP: s Prime of minor
-- statement:
--   The SP construction uses the s Prime of minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SPrimeOfMinor.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SPrimeOfMinor.lean#L11-L12

import Definitions.hex_5e.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOfAlt
import Definitions.hex_e9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_Bridge
import Definitions.hex_88.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_CayDiv
import Definitions.hex_51.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_DerivationConstantVanishes
import Definitions.hex_cf.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_DetEqZeroOfRankLt
import Definitions.hex_63.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorZ
import Definitions.hex_9c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SecOneConst
import Definitions.hex_c1.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOfMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP

theorem PositivityTheory.Rg.Sw.SP.sPrime_of_minor (h : MinorFormula) : SPrime := by sorry
