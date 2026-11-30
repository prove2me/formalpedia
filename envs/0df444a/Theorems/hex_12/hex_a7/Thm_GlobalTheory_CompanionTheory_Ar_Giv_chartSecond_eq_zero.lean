-- Prove2me | Theorems.hex_12.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartSecond_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.chartSecond_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:08.453315+00:00
-- url     : https://prove2.me/theorems/12a7a39a-3b51-521c-9315-aa5a0c145f9b
-- title:
--   Giv: chart Second eq zero
-- statement:
--   The Giv construction uses the chart Second eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L281-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L281-L298

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F F' : HermLattice K i}

theorem GlobalTheory.CompanionTheory.Ar.Giv.chartSecond_eq_zero (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (v u : T) {P : 𝓞 K → Prop}
    (hP : ∀ ω, P ω → chartScale b' a v u ω = 0) {φ : dualLattice F}
    (hφ : (φ : Fin i → K) ∈ Submodule.span ℤ
      {ψ | ∃ c : 𝓞 K, P c ∧ ∃ χ ∈ dualLattice F, ψ = algebraMap (𝓞 K) K c • χ}) :
    chartSecond b b' a v u φ = 0 := by sorry
