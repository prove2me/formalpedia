-- Prove2me | Theorems.hex_1c.hex_33.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:23.332059+00:00
-- url     : https://prove2.me/theorems/1c3363d9-d3cb-59d3-a75b-fad9dd4281af
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates forall mem of 04be19a47b31: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates forall mem of 04be19a47b31
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates forall mem of 04be19a47b31 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates forall mem of 04be19a47b31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L131-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L131-L163

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31 (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {m : ℕ} {g : Fin m → Fin i → K}
    (hg : Submodule.span (𝓞 K) (Set.range g) = F'.lattice) (𝔪 : Ideal (𝓞 K)) {φ : Fin i → K}
    (hφ : φ ∈ dualLattice F) (h0 : ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = φ ⬝ᵥ y → c ∈ 𝔪)
    (hj : ∀ j, ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = φ ⬝ᵥ g j → c ∈ 𝔪) :
    ∀ x ∈ F.lattice, ∃ c ∈ 𝔪, algebraMap (𝓞 K) K c = φ ⬝ᵥ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«forall_mem_of» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31
