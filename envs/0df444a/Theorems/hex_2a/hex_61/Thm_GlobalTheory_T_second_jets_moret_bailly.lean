-- Prove2me | Theorems.hex_2a.hex_61.Thm_GlobalTheory_T_second_jets_moret_bailly
-- name    : GlobalTheory.T.second_jets_moret_bailly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:06:16.740402+00:00
-- url     : https://prove2.me/theorems/2a614724-0cef-5319-bde5-5426d80bbf91
-- title:
--   T: second jets moret bailly
-- statement:
--   The T construction uses the second jets moret bailly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondJetsMoretBaillyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondJetsMoretBaillyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_91.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBailly
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBaillyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.second_jets_moret_bailly : Hypotheses2 → GlobalTheory.Published.MoretBaillyModel → GlobalTheory.LieHt.SecJets4 := by sorry
