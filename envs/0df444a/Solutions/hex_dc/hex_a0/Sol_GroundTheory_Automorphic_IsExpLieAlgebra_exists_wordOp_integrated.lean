-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.exists_wordOp_integrated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:47:50.553922+00:00
-- url     : https://prove2.me/submissions/f9e4805c-ef60-4962-bee8-838771f19295

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_b8.hex_21.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isTestFunction_testDeriv
import Theorems.hex_3b.hex_3a.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_integrated
import Theorems.hex_3d.hex_fe.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1) {f : G → ℂ} (hf : h.IsTestFunction f) :
    ∀ {k : ℕ} (Y : Fin k → 𝔤), ∃ f' : G → ℂ, h.IsTestFunction f' ∧
      ∀ x : E, h.wordOp π Y (π.integrated μ f x) = π.integrated μ f' x
  | 0, _ => ⟨f, hf, fun _ => rfl⟩
  | k + 1, Y => by
    obtain ⟨f', hf', e⟩ := solution hπ hf (Fin.tail Y)
    refine ⟨h.testDeriv (Y 0) f', h.isTestFunction_testDeriv hf' (Y 0), fun x => ?_⟩
    rw [wordOp_succ, e, h.derivOp_integrated π μ hπ hf' x (Y 0)]
end GroundTheory.Automorphic.IsExpLieAlgebra
