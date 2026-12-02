-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.tsgPoly_linePoly_smul_toWt_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:16.652159+00:00
-- url     : https://prove2.me/submissions/7fa85157-2452-4a61-901a-d38d455c1e49

import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI GlobalTheory.CompanionTheory.Ar.PB

theorem solution :
    (∀ (D : ℕ) (κ : ℕ → ℝ) (v : ℝ) (Q : Polynomial ℝ), tsgPoly D κ (Polynomial.C v * Q) = Polynomial.C v * tsgPoly D κ Q) ∧
    (∀ (σ : Type) (c : σ → ℝ) (e : σ → ℤ) (v : ℝ) (Q : MvPolynomial σ ℝ), linePoly c e (C v * Q) = Polynomial.C v * linePoly c e Q) ∧
    ∀ (Ψ : Type) (N : ℕ), Function.Injective (toWt : MvPolynomial (Ψ × Fin N) ℝ → MvPolynomial (Ψ × Fin N) ℝ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro D κ v Q
    by_cases hv : v = 0
    · simp [hv, tsgPoly]
    · rw [tsgPoly, tsgPoly, Polynomial.natDegree_C_mul hv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hodd : Odd n
      · simp only [if_pos hodd, Polynomial.coeff_C_mul]
        simp only [Polynomial.C_mul]
        ring
      · simp [hodd]
  · intro σ c e v Q
    simp [linePoly]
  · intro Ψ N
    let invX : Ψ × Fin N → MvPolynomial (Ψ × Fin N) ℝ :=
      fun p => ∑ j ∈ Finset.Ici p.2, X (p.1,j)
    let inv : MvPolynomial (Ψ × Fin N) ℝ →ₐ[ℝ] MvPolynomial (Ψ × Fin N) ℝ := aeval invX
    have hi (p : Ψ × Fin N) : inv (X p) = invX p := by simp [inv]
    have hg (p : Ψ × Fin N) : inv (gapX p) = X p := by
      simp only [gapX, map_sub, hi]
      by_cases h : (p.2 : ℕ) + 1 < N
      · simp only [dif_pos h, hi]
        have hs : Finset.Ici p.2 = insert p.2 (Finset.Ici (⟨(p.2 : ℕ) + 1, h⟩ : Fin N)) := by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
          omega
        dsimp only [invX]
        rw [hs, Finset.sum_insert]
        · simp
        · simp only [Finset.mem_Ici, Fin.le_def]
          omega
      · simp only [dif_neg h, map_zero, sub_zero]
        have hs : Finset.Ici p.2 = {p.2} := by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
          omega
        simp [invX, hs]
    have hcomp : inv.comp (toWt (Ψ := Ψ) (N := N)) = AlgHom.id ℝ _ := by
      apply MvPolynomial.algHom_ext
      intro p
      simpa only [AlgHom.comp_apply, toWt, aeval_X, AlgHom.id_apply] using hg p
    intro P Q hPQ
    have hp := congrArg inv hPQ
    simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using hp

#check solution
#print axioms solution
