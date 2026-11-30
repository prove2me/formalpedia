-- Prove2me | Theorems.hex_08.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_comp_compatChart_symm_d0d53b55f0e2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_comp_compatChart_symm_d0d53b55f0e2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:56.525084+00:00
-- url     : https://prove2.me/theorems/08f6ee9a-e83b-565a-810f-00152f8f6979
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free holo On comp compat Chart symm d0d53b55f0e2: P2 M Ground Theory Heights  Heights Lower Bound Free holo On comp compat Chart symm d0d53b55f0e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free holo On comp compat Chart symm d0d53b55f0e2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free holo On comp compat Chart symm d0d53b55f0e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PProjHoloLocal.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PProjHoloLocal.lean#L13-L30

import Mathlib
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_81.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLocalOrbitChart
import Definitions.hex_a5.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StInjectiveHolomorphicInverse
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_comp_compatChart_symm_d0d53b55f0e2 {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : ReciprocityTheory.AnForm.M.FinHolAtlas d X} {e : OpenPartialHomeomorph X (Fin d → ℂ)}
    (he : ReciprocityTheory.AnForm.M.IsCompatChart A e) {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g)
    {u : Fin d → ℂ} (hu : u ∈ e.target) (huU : e.symm u ∈ U) :
    DifferentiableAt ℂ (g ∘ e.symm) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«holoOn_comp_compatChart_symm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_comp_compatChart_symm_d0d53b55f0e2
