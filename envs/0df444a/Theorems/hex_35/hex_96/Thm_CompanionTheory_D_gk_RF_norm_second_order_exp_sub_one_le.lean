-- Prove2me | Theorems.hex_35.hex_96.Thm_CompanionTheory_D_gk_RF_norm_second_order_exp_sub_one_le
-- name    : CompanionTheory.D.gk.RF.norm_second_order_exp_sub_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:15:12.734171+00:00
-- url     : https://prove2.me/theorems/35963106-9aec-5bd3-a754-e2cc662e36a3
-- title:
--   RF: norm second order exp sub one le
-- statement:
--   The RF construction uses the norm second order exp sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L69-L81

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
variable {n : ℕ} {ε : Fin n → Bool}

theorem CompanionTheory.D.gk.RF.norm_second_order_exp_sub_one_le {A : Matrix (Fin n) (Fin n) ℂ} {a : ℝ} (h : ∀ i j, ‖A i j‖ ≤ a) (i j : Fin n) :
    ‖(ex2 A - 1) i j‖ ≤ a + n * a ^ 2 := by sorry
