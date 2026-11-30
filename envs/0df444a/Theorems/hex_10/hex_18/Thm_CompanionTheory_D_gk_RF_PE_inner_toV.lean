-- Prove2me | Theorems.hex_10.hex_18.Thm_CompanionTheory_D_gk_RF_PE_inner_toV
-- name    : CompanionTheory.D.gk.RF.PE.inner_toV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:14:57.330373+00:00
-- url     : https://prove2.me/theorems/10181174-4f15-5ae5-bb23-b99598aa4ded
-- title:
--   PE: inner to V
-- statement:
--   The PE construction uses the inner to V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L171-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L171-L180

import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
import Definitions.hex_94.hex_f1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.PE.inner_toV (a b : InfinitePlace I.F → Fin I.n → ℂ) :
    ⟪toV I fun v => Formalism.REAL.Jm (I.ε v) *ᵥ a v, toV I b⟫_ℝ = ∑ v, (hf (Formalism.REAL.Jm (I.ε v)) (a v) (b v)).re := by sorry
