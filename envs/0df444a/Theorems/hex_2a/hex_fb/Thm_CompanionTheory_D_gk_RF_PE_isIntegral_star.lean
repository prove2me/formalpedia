-- Prove2me | Theorems.hex_2a.hex_fb.Thm_CompanionTheory_D_gk_RF_PE_isIntegral_star
-- name    : CompanionTheory.D.gk.RF.PE.isIntegral_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:30:24.774507+00:00
-- url     : https://prove2.me/theorems/2afbed0c-b525-5b2b-b0d8-182f94fe7b82
-- title:
--   PE: is Integral star
-- statement:
--   The PE construction uses the is Integral star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L90-L91

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.PE.isIntegral_star {E : Type} [Field E] [StarRing E] {x : E} (hx : IsIntegral ℤ x) : IsIntegral ℤ (star x) := by sorry
