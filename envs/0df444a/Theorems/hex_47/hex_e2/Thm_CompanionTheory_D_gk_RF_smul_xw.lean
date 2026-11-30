-- Prove2me | Theorems.hex_47.hex_e2.Thm_CompanionTheory_D_gk_RF_smul_xw
-- name    : CompanionTheory.D.gk.RF.smul_xw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:24.17068+00:00
-- url     : https://prove2.me/theorems/47e210f2-bbe0-5c0a-9ad2-e1089cdeab12
-- title:
--   RF: smul xw
-- statement:
--   The RF construction uses the smul xw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L98-L99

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
variable {K : Type} [Field K] [StarRing K] {n : ℕ} (J : Matrix (Fin n) (Fin n) K)

theorem CompanionTheory.D.gk.RF.smul_xw (c : K) (w b : Fin n → K) : c • xw J w b = xw (c • J) w b := by sorry
