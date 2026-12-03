-- Prove2me | Theorems.hex_20.hex_f1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_integrated_eq_of_zkFinite
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.exists_integrated_eq_of_zkFinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:13.123258+00:00
-- url     : https://prove2.me/theorems/20f1772e-3961-5fe6-a3a1-fc1d7ae0e021
-- title:
--   Is Exp Lie Algebra: exists integrated eq of zk Finite
-- statement:
--   The Is Exp Lie Algebra construction uses the exists integrated eq of zk Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/VectorKernel.lean#L110-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/VectorKernel.lean#L110-L167

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_4b.hex_d5.Def_GroundTheory_AutomorphicForms_GKModules_VectorKernel
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
variable [MeasurableSpace G] [BorelSpace G]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.exists_integrated_eq_of_zkFinite [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    (Kc : Subgroup G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ h.lieSubalgebra) (b : Module.Basis ι ℝ h.lieSubalgebra) (ε : ι → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (horth : ∀ i j, B (b i) (b j) = if i = j then ε i else 0)
    (hsymm : ∀ X Y : h.lieSubalgebra, B X Y = B Y X)
    (hinv : ∀ X Y Z : h.lieSubalgebra, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆)
    (hK : ∀ i, ε i = -1 → ∀ t : ℝ, h.expG (t • h.ofLie (b i)) ∈ Kc)
    (v : h.smoothVectors π)
    (hvK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kc => π k (v : E))))
    (hvZ : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun z => h.uAction π z v) '' (h.centerU : Set _))))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ κ : G → ℂ, h.IsTestFunction κ ∧ tsupport κ ⊆ U ∧ π.integrated μ κ v = v := by sorry
