-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.negX_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:32:48.094998+00:00
-- url     : https://prove2.me/submissions/bb2db10e-a5d5-4aa3-a79b-0ad2ad8116f6

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

open MvPolynomial

theorem p2m_negX_monomial_aux {σ R : Type*} [CommRing R]
    (m : σ →₀ ℕ) (c : R) :
    aeval (fun x : σ => -(X x : MvPolynomial σ R)) (monomial m c) =
      monomial m ((-1) ^ m.degree * c) := by
  classical
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  have hp :
      (m.prod fun i k => (-(X i : MvPolynomial σ R)) ^ k) =
        (-1 : MvPolynomial σ R) ^ m.degree * (m.prod fun i k => X i ^ k) := by
    calc
      (m.prod fun i k => (-(X i : MvPolynomial σ R)) ^ k) =
          m.prod (fun i k => (-1 : MvPolynomial σ R) ^ k * X i ^ k) :=
        Finsupp.prod_congr fun i hi => neg_pow (X i : MvPolynomial σ R) (m i)
      _ = (m.prod fun _ k => (-1 : MvPolynomial σ R) ^ k) *
          (m.prod fun i k => X i ^ k) := Finsupp.prod_mul
      _ = (-1 : MvPolynomial σ R) ^ m.degree * (m.prod fun i k => X i ^ k) := by
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  simp only [map_mul, map_pow, map_neg, map_one]
  ac_rfl

theorem solution (m : Ψ × Fin N →₀ ℕ) (c : ℝ) :
    negX (monomial m c : RP Ψ N) = monomial m ((-1) ^ m.degree * c) := by
  simpa only [GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.negX] using
    p2m_negX_monomial_aux (R := ℝ) m c
