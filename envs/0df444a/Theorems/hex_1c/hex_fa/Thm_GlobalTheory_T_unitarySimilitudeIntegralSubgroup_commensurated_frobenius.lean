-- Prove2me | Theorems.hex_1c.hex_fa.Thm_GlobalTheory_T_unitarySimilitudeIntegralSubgroup_commensurated_frobenius
-- name    : GlobalTheory.T.unitarySimilitudeIntegralSubgroup_commensurated_frobenius
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:16:18.080151+00:00
-- url     : https://prove2.me/theorems/1cfa33c4-922c-52ad-92b5-44d090ae175c
-- title:
--   T: unitary Similitude Integral Subgroup commensurated frobenius
-- statement:
--   The T construction uses the unitary Similitude Integral Subgroup commensurated frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_54.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitarySimilitudeIntegralSubgroup_commensurated_frobenius : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ), 0 < r → (∀ g : Gr G r, Subgroup.Commensurable ((KHT p G.m G.n r G.Fw).map (MulAut.conj g).toMonoidHom) (KHT p G.m G.n r G.Fw)) ∧ (KHT p G.m G.n r G.Fw).comap (inclG G r) = Kp0 G ∧ (KHT p G.m G.n r G.Fw).map (sigG G r) ≤ KHT p G.m G.n r G.Fw := by sorry
