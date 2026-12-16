-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExRefEff.abel
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:28:39.435084+00:00
-- url     : https://prove2.me/submissions/0329eaa4-9264-4105-929e-b51765650add

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_f2.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerDegreeStatement
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_6d.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalReferenceGapPositiveStatement
import Definitions.hex_28.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogFormStatement
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_ba.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEffectiveWeightSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff
theorem _root_.solution (N : ℕ) (f x : Fin N → ℤ) :
    ∑ i : Fin N, (f i - if h : (i : ℕ) + 1 < N then f ⟨i + 1, h⟩ else 0) * ∑ k ∈ Finset.Iic i, x k =
      ∑ k, f k * x k := by
  classical
  set F : ℕ → ℤ := fun n => if h : n < N then f ⟨n, h⟩ else 0 with hF
  have hd : ∀ i : Fin N, (f i - if h : (i : ℕ) + 1 < N then f ⟨i + 1, h⟩ else 0) = F i - F (i + 1) := by
    intro i; simp [hF, i.2]
  have tele : ∀ k M : ℕ, k ≤ M → ∑ n ∈ Finset.range M, (if k ≤ n then F n - F (n + 1) else 0) = F k - F M := by
    intro k M hk
    induction M with
    | zero =>
      obtain rfl : k = 0 := by omega
      simp
    | succ M ih =>
      rcases Nat.lt_or_ge M k with h | h
      · have : k = M + 1 := by omega
        subst this
        rw [Finset.sum_eq_zero]
        · simp
        intro n hn
        simp only [Finset.mem_range] at hn
        rw [if_neg (by omega)]
      · rw [Finset.sum_range_succ, ih h, if_pos h]; ring
  have hIic : ∀ i : Fin N, (Finset.Iic i) = Finset.univ.filter (fun k => k ≤ i) := by
    intro i; ext k; simp
  simp_rw [hd, Finset.mul_sum, hIic, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ i : Fin N, (if k ≤ i then (F i - F (i + 1)) * x k else 0) = (if (k : ℕ) ≤ (i : ℕ) then F i - F (i + 1) else 0) * x k := by
    intro i; simp only [Fin.le_iff_val_le_val]; split_ifs <;> simp
  simp_rw [this, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun n => if (k : ℕ) ≤ n then F n - F (n + 1) else 0) N, tele k N k.2.le]
  simp [hF, k.2]
