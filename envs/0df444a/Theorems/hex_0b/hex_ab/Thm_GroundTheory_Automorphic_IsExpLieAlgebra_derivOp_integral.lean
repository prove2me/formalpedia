-- Prove2me | Theorems.hex_0b.hex_ab.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_integral
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:47.601652+00:00
-- url     : https://prove2.me/theorems/0babb2d5-1286-5d73-a80a-06c98986e723
-- title:
--   Is Exp Lie Algebra: deriv Op integral
-- statement:
--   The Is Exp Lie Algebra construction uses the deriv Op integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L33-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L33-L72

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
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

theorem GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integral (hπ : ∀ g, ‖π g‖ ≤ 1) {f : G → ℂ} (hf : h.IsTestFunction f)
    {u : G → E} (hu : Continuous u) (hus : ∀ g, h.IsSmoothVector π (u g)) (X : 𝔤)
    (hdu : Continuous fun g => h.derivOp π X (u g))
    (hz : h.IsSmoothVector π (∫ g, f g • u g ∂μ)) :
    h.derivOp π X (∫ g, f g • u g ∂μ) = ∫ g, f g • h.derivOp π X (u g) ∂μ := by sorry
