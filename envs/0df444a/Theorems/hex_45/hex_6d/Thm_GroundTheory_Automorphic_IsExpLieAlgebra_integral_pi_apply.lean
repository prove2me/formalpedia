-- Prove2me | Theorems.hex_45.hex_6d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_pi_apply
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.integral_pi_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:52.421531+00:00
-- url     : https://prove2.me/theorems/456dc685-eb7c-5c00-bb80-d72486455364
-- title:
--   Is Exp Lie Algebra: integral pi apply
-- statement:
--   The Is Exp Lie Algebra construction uses the integral pi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L301-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L301-L304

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
open scoped ContDiff InnerProductSpace Manifold
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.integral_pi_apply [MeasurableSpace G] {ι : Type*} [Fintype ι] {μ : Measure G} {F : G → ι → E}
    (hF : Integrable F μ) (i : ι) : (∫ g, F g ∂μ) i = ∫ g, F g i ∂μ := by sorry
