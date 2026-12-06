-- Prove2me | Theorems.hex_26.hex_78.Thm_GlobalTheory_Cusp_SmoothParam_hasFDerivAt_param
-- name    : GlobalTheory.Cusp.SmoothParam.hasFDerivAt_param
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:06:35.438809+00:00
-- url     : https://prove2.me/theorems/2678bb57-d7e2-5e78-8286-284be97cd26a
-- title:
--   Smooth Param: has FDeriv At param
-- statement:
--   The Smooth Param construction uses the has FDeriv At param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L48-L71

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFami
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.SmoothParam
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]

theorem GlobalTheory.Cusp.SmoothParam.hasFDerivAt_param {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hc : Cocompact Γ N) (H : G → (Fin k → ℝ) → E)
    (hinv : ∀ γ ∈ Γ, ∀ x t, H (γ * x) t = H x t) (hd : ∀ x, Differentiable ℝ (H x))
    (h0 : Continuous fun p : G × (Fin k → ℝ) => H p.1 p.2)
    (h1 : Continuous fun p : G × (Fin k → ℝ) => fderiv ℝ (H p.1) p.2) (g : G) (t₀ : Fin k → ℝ) :
    HasFDerivAt (fun t => ∫ q, H ((q.out : N) * g) t ∂probMeasure Γ N)
      (∫ q, fderiv ℝ (H ((q.out : N) * g)) t₀ ∂probMeasure Γ N) t₀ := by sorry
