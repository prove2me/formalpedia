-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.SchurTwo.evalAt_schur_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:42.34356+00:00
-- url     : https://prove2.me/submissions/5b593f28-14ae-483f-81f4-1f0da0b25d07

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_60.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurPolynomialGL2Sum
import Theorems.hex_4e.hex_3f.Thm_GlobalTheory_CompanionTheory_WS_SchurTwo_schur_two_eq_sum
import Theorems.hex_20.hex_47.Thm_GlobalTheory_CompanionTheory_WS_SchurTwo_evalAt_monomial_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.SchurTwo
open GroundTheory.Automorphic.Spherical
namespace GlobalTheory.CompanionTheory.WS.SchurTwo
theorem _root_.solution :
    ∀ (x y : ℂˣ) (A D : ℤ), D ≤ A → Spherical.evalAt ![x, y] (Spherical.schur ![A, D]) = ∑ j ∈ Finset.Icc D A, (x : ℂ) ^ (A + D - j) * (y : ℂ) ^ j := by
  intro x y A D h
  rw [schur_two_eq_sum A D h, map_sum]
  exact Finset.sum_congr rfl fun j _ => evalAt_monomial_two x y _ _
end GlobalTheory.CompanionTheory.WS.SchurTwo
