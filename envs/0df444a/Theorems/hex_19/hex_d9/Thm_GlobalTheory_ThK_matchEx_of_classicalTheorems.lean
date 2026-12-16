-- Prove2me | Theorems.hex_19.hex_d9.Thm_GlobalTheory_ThK_matchEx_of_classicalTheorems
-- name    : GlobalTheory.ThK.matchEx_of_classicalTheorems
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:18:13.62614+00:00
-- url     : https://prove2.me/theorems/19d9365d-1533-5a6c-b478-57cff255b119
-- title:
--   Th K: match Ex of classical Theorems
-- statement:
--   The Th K construction uses the match Ex of classical Theorems property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatchingExists.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatchingExists.lean#L138-L141

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.matchEx_of_classicalTheorems (hK : KP) : MatchEx := by sorry
