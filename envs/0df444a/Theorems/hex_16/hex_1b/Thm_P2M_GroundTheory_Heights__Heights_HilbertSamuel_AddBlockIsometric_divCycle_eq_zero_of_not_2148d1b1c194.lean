-- Prove2me | Theorems.hex_16.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_zero_of_not_2148d1b1c194
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_zero_of_not_2148d1b1c194
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:10.190514+00:00
-- url     : https://prove2.me/theorems/161b4e56-74d9-5a3f-ae09-803029c2a418
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle eq zero of not 2148d1b1c194: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle eq zero o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle eq zero of not 2148d1b1c194 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric div Cycle eq zero of not 2148d1b1c194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L23-L29

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_zero_of_not_2148d1b1c194 {P W : Ideal (MRing ι)} (f : MRing ι)
    (h : ¬ (W.IsPrime ∧ IsRelevant W ∧ P ≤ W)) : divCycle P f W = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«divCycle_eq_zero_of_not» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_zero_of_not_2148d1b1c194
