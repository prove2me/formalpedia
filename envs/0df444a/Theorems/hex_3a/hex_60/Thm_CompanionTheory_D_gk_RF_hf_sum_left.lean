-- Prove2me | Theorems.hex_3a.hex_60.Thm_CompanionTheory_D_gk_RF_hf_sum_left
-- name    : CompanionTheory.D.gk.RF.hf_sum_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:39:40.799894+00:00
-- url     : https://prove2.me/theorems/3a60a857-6c26-49c5-b3db-db500a1f7fa3
-- title:
--   RF: hf sum left
-- statement:
--   The RF construction uses the hf sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/NilpotentSubgroupRepresentation.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/NilpotentSubgroupRepresentation.lean#L168-L170

import Definitions.hex_fe.hex_9c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpAlg
import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
variable {K : Type} [Field K] [StarRing K] {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {W : Submodule K (Fin n → K)}

theorem CompanionTheory.D.gk.RF.hf_sum_left {ι : Type} (s : Finset ι) (x : ι → Fin n → K) (y : Fin n → K) :
    hf J (∑ i ∈ s, x i) y = ∑ i ∈ s, hf J (x i) y := by sorry
