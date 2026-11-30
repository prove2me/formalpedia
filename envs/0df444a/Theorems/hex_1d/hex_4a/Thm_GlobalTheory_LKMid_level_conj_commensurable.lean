-- Prove2me | Theorems.hex_1d.hex_4a.Thm_GlobalTheory_LKMid_level_conj_commensurable
-- name    : GlobalTheory.LKMid.level_conj_commensurable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:43.358172+00:00
-- url     : https://prove2.me/theorems/1d4af7e9-4012-5bb1-888c-886b25d45c53
-- title:
--   LKMid: level conj commensurable
-- statement:
--   The LKMid construction uses the level conj commensurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenLevelConjCommensurable.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenLevelConjCommensurable.lean#L9-L14

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfCompactOpen
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLevelConjCommensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.level_conj_commensurable : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (g : G.GAf),
    Subgroup.Commensurable (L.K.toSubgroup.map (MulAut.conj g).toMonoidHom) L.K.toSubgroup := by sorry
