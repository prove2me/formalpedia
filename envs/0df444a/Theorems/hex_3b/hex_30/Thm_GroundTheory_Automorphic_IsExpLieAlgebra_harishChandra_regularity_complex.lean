-- Prove2me | Theorems.hex_3b.hex_30.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_harishChandra_regularity_complex
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.harishChandra_regularity_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:45:46.544397+00:00
-- url     : https://prove2.me/theorems/3b306024-5dec-46f1-ae91-2eb5b27355fc
-- title:
--   Is Exp Lie Algebra: harish Chandra regularity complex
-- statement:
--   The Is Exp Lie Algebra construction uses the harish Chandra regularity complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L381-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L381-L394

import Mathlib
import Definitions.hex_b9.hex_31.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ContDiffCompCoordEquiv
import Definitions.hex_30.hex_91.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpChart
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open Matrix
open scoped Matrix.Norms.L2Operator
open GroundTheory.Automorphic.IsExpLieAlgebra

theorem GroundTheory.Automorphic.IsExpLieAlgebra.harishChandra_regularity_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix ι ι ℂ)ˣ} {𝔤 : Submodule ℝ (Matrix ι ι ℂ)} (h : IsExpLieAlgebra G 𝔤)
    (hstar : ∀ X ∈ 𝔤, Xᴴ ∈ 𝔤) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : h.IsSmoothFun f) (hK : IsRightKFinite (maxCompact G) f)
    (hZ : h.IsZFinite ⟨f, hf⟩) :
    (∀ g : G, AnalyticAt ℝ (fun Y : 𝔤 => f (g * h.expG Y)) 0) ∧
    ∀ U ∈ 𝓝 (1 : G), ∃ α : G → ℂ, (letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ α) ∧
      HasCompactSupport α ∧ tsupport α ⊆ U ∧ ∀ g : G, f g = ∫ y, f (g * y⁻¹) * α y ∂μ := by sorry
