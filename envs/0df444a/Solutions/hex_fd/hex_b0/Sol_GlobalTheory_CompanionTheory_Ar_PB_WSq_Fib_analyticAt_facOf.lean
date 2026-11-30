-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_facOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:27.068155+00:00
-- url     : https://prove2.me/submissions/f0e89b87-d683-4a82-a0c0-dc1f5182a756

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_0e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifthStatement
import Definitions.hex_25.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoByTwoMinorGramIdentityStatement
import Definitions.hex_5f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonicStatement
import Definitions.hex_0e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChartStatement
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnipotentValueNeZeroStatement
import Definitions.hex_4a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZeroStatement
import Definitions.hex_bc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSixth
import Theorems.hex_8a.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_minorIJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution {e N : ℕ} (j : ℕ) (a i : Fin N) (A : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (z : Fin e → ℂ)
    (hA : ∀ r s, AnalyticAt ℂ (fun u => A u r s) z) :
    AnalyticAt ℂ (fun u => facOf N j a (A u) i) z := by
  unfold facOf
  by_cases h₁ : (i : ℕ) + 1 = j
  · by_cases h₂ : (a : ℕ) < j
    · simp only [h₁, h₂, if_true]
      exact analyticAt_minorIJ A z hA _ _
    · simp only [h₁, h₂, if_true, if_false]
      exact analyticAt_const
  · simp only [h₁, if_false]
    exact analyticAt_minorIJ A z hA _ _
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
