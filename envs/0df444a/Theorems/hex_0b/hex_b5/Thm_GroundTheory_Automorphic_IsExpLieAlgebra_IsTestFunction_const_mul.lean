-- Prove2me | Theorems.hex_0b.hex_b5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_const_mul
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.IsTestFunction.const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:56:52.56619+00:00
-- url     : https://prove2.me/theorems/0bb52227-b6d5-5ef3-a5fc-9c408cf7083d
-- title:
--   Is Test Function: const mul
-- statement:
--   The Is Test Function construction uses the const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L32-L39

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {h}

theorem GroundTheory.Automorphic.IsExpLieAlgebra.IsTestFunction.const_mul {γ : G → ℂ} (hγ : h.IsTestFunction γ) (c : ℂ) :
    h.IsTestFunction (fun y => c * γ y) := by sorry
