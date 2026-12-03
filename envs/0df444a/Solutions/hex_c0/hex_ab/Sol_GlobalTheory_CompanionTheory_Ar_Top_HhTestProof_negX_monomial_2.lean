-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.negX_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:09:59.598349+00:00
-- url     : https://prove2.me/submissions/282bccdf-a6da-4ddf-b400-aa9d446fe079

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
namespace GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
theorem _root_.solution (m : Ψ × Fin N →₀ ℕ) (c : ℝ) :
    negX (monomial m c : RP Ψ N) = monomial m ((-1) ^ m.degree * c) := by
  have h1 : (m.prod fun i k => (-X i : RP Ψ N) ^ k) =
      C ((-1) ^ m.degree) * m.prod fun i k => (X i : RP Ψ N) ^ k := by
    rw [Finsupp.prod, Finsupp.prod]
    have : ∀ i ∈ m.support, (-X i : RP Ψ N) ^ m i = C ((-1) ^ m i) * X i ^ m i := by
      intro i _
      rw [neg_pow, map_pow, map_neg, map_one]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [negX, aeval_monomial, h1, monomial_eq (a := (-1) ^ m.degree * c), map_mul, algebraMap_eq]
  ring
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
