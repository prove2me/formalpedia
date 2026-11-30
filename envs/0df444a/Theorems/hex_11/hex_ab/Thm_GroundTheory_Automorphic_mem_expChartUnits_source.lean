-- Prove2me | Theorems.hex_11.hex_ab.Thm_GroundTheory_Automorphic_mem_expChartUnits_source
-- name    : GroundTheory.Automorphic.mem_expChartUnits_source
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:54:41.051775+00:00
-- url     : https://prove2.me/theorems/11abde66-c58d-5eab-9ba8-352aa00659bf
-- title:
--   Automorphic: mem exp Chart Units source
-- statement:
--   The Automorphic construction uses the mem exp Chart Units source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealGroupsLie.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealGroupsLie.lean#L121-L123

import Mathlib
import Definitions.hex_98.hex_5a.Def_GroundTheory_AutomorphicForms_RealGroupsLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set
set_option linter.unusedSectionVars false
variable (𝕂 : Type*) [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
local notation "𝔢" => expPartialHomeomorph 𝕂 𝔸

theorem GroundTheory.Automorphic.mem_expChartUnits_source (g : 𝔸ˣ) : g ∈ (expChartUnits 𝕂 g).source := by sorry
