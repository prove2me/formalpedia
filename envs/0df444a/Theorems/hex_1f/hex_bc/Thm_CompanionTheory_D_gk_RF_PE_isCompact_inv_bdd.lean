-- Prove2me | Theorems.hex_1f.hex_bc.Thm_CompanionTheory_D_gk_RF_PE_isCompact_inv_bdd
-- name    : CompanionTheory.D.gk.RF.PE.isCompact_inv_bdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:14:59.799056+00:00
-- url     : https://prove2.me/theorems/1fbce363-b86f-5ed7-b503-53f2f51db0c7
-- title:
--   PE: is Compact inv bdd
-- statement:
--   The PE construction uses the is Compact inv bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L124-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L124-L138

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

theorem CompanionTheory.D.gk.RF.PE.isCompact_inv_bdd (K : ℝ) : IsCompact {x : I.Ginf | ∀ v i j, ‖uMat (x v)⁻¹ i j‖ ≤ K} := by sorry
