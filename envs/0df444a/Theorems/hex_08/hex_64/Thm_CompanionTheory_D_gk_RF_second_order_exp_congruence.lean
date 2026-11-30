-- Prove2me | Theorems.hex_08.hex_64.Thm_CompanionTheory_D_gk_RF_second_order_exp_congruence
-- name    : CompanionTheory.D.gk.RF.second_order_exp_congruence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:15:23.663236+00:00
-- url     : https://prove2.me/theorems/0864ec24-ecd7-5511-bea8-0dc1eb14a885
-- title:
--   RF: second order exp congruence
-- statement:
--   The RF construction uses the second order exp congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L172-L182

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.second_order_exp_congruence (M : ℕ) {Y : Matrix (Fin I.n) (Fin I.n) I.E} (hY : ∀ i j, IsIntegral ℤ (Y i j)) :
    Cong I M (ex2 (((2 * M : ℕ) : I.E) • Y)) := by sorry
