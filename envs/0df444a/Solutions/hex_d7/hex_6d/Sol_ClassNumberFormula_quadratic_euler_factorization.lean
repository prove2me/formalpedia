-- Prove2me | solution 1 for ClassNumberFormula.quadratic_euler_factorization
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:07:47.027424+00:00
-- url     : https://prove2.me/submissions/8be0f4cd-4d3a-421f-ab72-a89777e0c13b

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_c7.hex_1e.Thm_ClassNumberFormula_quadratic_ideal_count_eq_sum_chi

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField Filter Topology
open scoped LSeries.notation

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ)) :
    ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s := by
  intro s hs
  have hL : χ.LFunction s = LSeries (fun n : ℕ => χ n) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hζ : riemannZeta s = LSeries (fun _ : ℕ => (1 : ℂ)) s :=
    (LSeries_one_eq_riemannZeta hs).symm
  have hsum1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_one_iff.mpr hs
  have hsumχ : LSeriesSummable (fun n : ℕ => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hcoeff : ∀ {n : ℕ}, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
        ((fun _ : ℕ => (1 : ℂ)) ⍟ fun k : ℕ => χ k) n := by
    intro n hn
    have hcount := ClassNumberFormula.quadratic_ideal_count_eq_sum_chi K hK χ hχ hn
    rw [hcount, LSeries.convolution_def]
    simp only [one_mul]
    rw [← Nat.map_div_left_divisors, Finset.sum_map]
    rfl
  have hLser :
      LSeries (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s =
        LSeries ((fun _ : ℕ => (1 : ℂ)) ⍟ fun k : ℕ => χ k) s :=
    LSeries_congr hcoeff s
  calc
    dedekindZeta K s
        = LSeries (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := rfl
    _ = LSeries ((fun _ : ℕ => (1 : ℂ)) ⍟ fun k : ℕ => χ k) s := hLser
    _ = LSeries (fun _ : ℕ => (1 : ℂ)) s * LSeries (fun n : ℕ => χ n) s :=
        LSeries_convolution' hsum1 hsumχ
    _ = riemannZeta s * χ.LFunction s := by
        rw [← hζ, ← hL]
