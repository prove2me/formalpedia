-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.continuous_pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:15.643009+00:00
-- url     : https://prove2.me/submissions/a1d9cc69-094c-4205-88df-99c176eb3267

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution (k : Fin 4) : Continuous (pp k) := by
  have h0 : Continuous fun z : ℂ => max z.re 0 := by fun_prop
  have h1 : Continuous fun z : ℂ => max z.im 0 := by fun_prop
  have h2 : Continuous fun z : ℂ => max (-z.re) 0 := by fun_prop
  have h3 : Continuous fun z : ℂ => max (-z.im) 0 := by fun_prop
  fin_cases k
  exacts [h0, h1, h2, h3]
end GlobalTheory.CompanionTheory.RankinUnfold
