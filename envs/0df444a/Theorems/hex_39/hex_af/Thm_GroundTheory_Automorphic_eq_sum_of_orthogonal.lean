-- Prove2me | Theorems.hex_39.hex_af.Thm_GroundTheory_Automorphic_eq_sum_of_orthogonal
-- name    : GroundTheory.Automorphic.eq_sum_of_orthogonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:14:56.638489+00:00
-- url     : https://prove2.me/theorems/39af339e-0b5d-4b22-96ce-ade12dca7dbe
-- title:
--   Automorphic: eq sum of orthogonal
-- statement:
--   The Automorphic construction uses the eq sum of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/Casimir.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/Casimir.lean#L37-L47

import Mathlib
import Definitions.hex_76.hex_a8.Def_GroundTheory_AutomorphicForms_GKModules_ZKFinite
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable (B : LinearMap.BilinForm ℝ L)
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ L) (ε : ι → ℝ)
variable {B b ε}

theorem GroundTheory.Automorphic.eq_sum_of_orthogonal [DecidableEq ι] (hε : ∀ i, ε i * ε i = 1)
    (horth : ∀ i j, B (b i) (b j) = if i = j then ε i else 0) (Y : L) :
    Y = ∑ j, (ε j * B (b j) Y) • b j := by sorry
