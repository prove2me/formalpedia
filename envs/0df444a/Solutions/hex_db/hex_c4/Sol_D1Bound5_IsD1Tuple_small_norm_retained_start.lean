-- Prove2me | solution 1 for D1Bound5.IsD1Tuple.small_norm_retained_start
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-23T23:39:10.999872+00:00
-- url     : https://prove2.me/submissions/cf6a4ea2-6ff7-404d-aa7b-f33f0731ad70

import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_da.hex_1a.Def_D1Bound5_CoherentIntegralForms_Definitions
import Definitions.hex_ea.hex_fc.Def_D1Bound5_CoherentPolynomialWeights_Definitions
import Definitions.hex_91.hex_41.Def_D1Bound5_CoherentQuotientForms_Definitions
import Definitions.hex_90.hex_49.Def_D1Bound5_CoherentRetainedMixedForms_Definitions
import Definitions.hex_c4.hex_5f.Def_D1Bound5_IsD1
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Theorems.hex_50.hex_d7.Thm_D1Bound5_IsD1Tuple_small_norm_retained_gap
import Theorems.hex_31.hex_b2.Thm_D1Bound5_IsD1Tuple_small_norm_retained_parameters
import Theorems.hex_4c.hex_83.Thm_D1Bound5_QuadInt_norm_nonneg
import Theorems.hex_25.hex_b8.Thm_D1Bound5_coherent_cpow_half_sq
import Theorems.hex_90.hex_f7.Thm_D1Bound5_coherent_direct_four
import Theorems.hex_fa.hex_23.Thm_D1Bound5_coherent_retained_mixed_common_sizes
import Theorems.hex_de.hex_33.Thm_D1Bound5_coherent_retained_mixed_first_terminal_large
import Theorems.hex_04.hex_7e.Thm_D1Bound5_coherent_retained_mixed_four_terminal_sizes
import Theorems.hex_eb.hex_e4.Thm_D1Bound5_coherent_terminal_root_norm_sq_bounds
import Theorems.hex_fb.hex_c7.Thm_D1Bound5_full_ring_coherent_four_one_le_norm
import Theorems.hex_d3.hex_c8.Thm_D1Bound5_one_le_norm_integer
import Theorems.hex_ff.hex_1e.Thm_D1Bound5_retained_mixed_four_start_scalar_gap

section
open Finset
open scoped NumberField
open Module

namespace D1Bound5

private theorem coherent_retained_mixed_subtuple
    {R : Type*} [CommRing R] {m n : ℕ} (a : Fin n → R) (ha : IsD1Tuple a)
    (i : Fin m → Fin n) (hi : Function.Injective i) : IsD1Tuple (fun j => a (i j)) :=
  ⟨ha.1.comp hi, fun j => ha.2.1 (i j), fun j k hjk => ha.2.2 (i j) (i k) (hi.ne hjk)⟩

/-- The retained start estimates for an actual ordered sextuple in the
one-small-entry frontier regimes.  The four-anchor form is proved nonzero using
its actual zero window and the repeated five-entry power gap, then its
full-ring integral lower bound supplies the final seventh-power gap. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (a : Fin 6 → 𝓞 K) (ha : IsD1Tuple a)
    (hmon : Monotone (fun i => ‖phi (a i : K)‖))
    (hN8 : ‖phi (a 0 : K)‖^2 ≤ 8)
    (hB : 3 ≤ ‖phi (a 1 : K)‖)
    (hcase :
      (‖phi (a 0 : K)‖^2 = 1 ∧ 8 ≤ ‖phi (a 1 : K)‖) ∨
      (‖phi (a 0 : K)‖^2 = 2 ∧ 4 ≤ ‖phi (a 1 : K)‖) ∨
      ‖phi (a 0 : K)‖^2 = 3 ∨ ‖phi (a 0 : K)‖^2 = 4 ∨
      5 ≤ ‖phi (a 0 : K)‖^2) :
    let A := ‖phi (a 0 : K)‖
    let B := ‖phi (a 1 : K)‖
    let S := ‖phi (a 2 : K)‖
    let T := ‖phi (a 3 : K)‖
    let C := ‖phi (a 4 : K)‖
    let D := ‖phi (a 5 : K)‖
    A^2*T^5/S^2 < C ∧ A^2*C^5/S^2 < D ∧ A^2*C^7/(S^2*T^4) < D ∧
      1000 < C ∧ 200*S < C ∧ 4*T < C ∧ 16*B*S*T < C ∧ 1000*C < D := by
  classical
  let f : 𝓞 K →+* ℂ := phi.comp (algebraMap (𝓞 K) K)
  let A := ‖f (a 0)‖
  let B := ‖f (a 1)‖
  let S := ‖f (a 2)‖
  let T := ‖f (a 3)‖
  let C := ‖f (a 4)‖
  let D := ‖f (a 5)‖
  let i4 : Fin 4 → Fin 6 := ![0,1,2,3]
  let i5 : Fin 5 → Fin 6 := ![0,1,2,3,4]
  let j5 : Fin 5 → Fin 6 := ![0,1,2,4,5]
  let b : Fin 4 → 𝓞 K := fun i => a (i4 i)
  let v : Fin 4 → ℂ := fun i => f (b i)
  have hi4 : Function.Injective i4 := by decide
  have hi5 : Function.Injective i5 := by decide
  have hj5 : Function.Injective j5 := by decide
  have hmi4 : Monotone i4 := by decide
  have hmi5 : Monotone i5 := by decide
  have hmj5 : Monotone j5 := by decide
  have hb := coherent_retained_mixed_subtuple a ha i4 hi4
  have hfirst := coherent_retained_mixed_subtuple a ha i5 hi5
  have hsecond := coherent_retained_mixed_subtuple a ha j5 hj5
  have hA : 1 ≤ A := one_le_norm_integer hK phi (ha.2.1 0)
  have hAB : A ≤ B := hmon (by decide : (0 : Fin 6) ≤ 1)
  have hBS : B ≤ S := hmon (by decide : (1 : Fin 6) ≤ 2)
  have hST : S ≤ T := hmon (by decide : (2 : Fin 6) ≤ 3)
  have hTC : T ≤ C := hmon (by decide : (3 : Fin 6) ≤ 4)
  have hCD : C ≤ D := hmon (by decide : (4 : Fin 6) ≤ 5)
  have hB3 : 3 ≤ B := hB
  have hS3 : 3 ≤ S := hB3.trans hBS
  have hA0 : 0 < A := by linarith only [hA]
  have hB0 : 0 < B := by linarith only [hB3]
  have hS0 : 0 < S := by linarith only [hS3]
  have hT0 : 0 < T := hS0.trans_le hST
  have hpos : 0 < A*B*S := by positivity
  have hparameters := IsD1Tuple.small_norm_retained_parameters hK phi b hb
    (hmon.comp hmi4) hN8 hB hcase
  have hfront : 2*A*B*S < T := hparameters.1
  have hAT48 : 48 ≤ A*T := hparameters.2
  have hrow : CoherentRetainedRow 48 (19/200) 15 := Or.inr ⟨rfl,rfl,rfl⟩
  have hCdata := IsD1Tuple.small_norm_retained_gap hK phi (fun i => a (i5 i)) hfirst
    (hmon.comp hmi5) hN8 hB hcase 48 (19/200) 15 hrow
  have hDdata := IsD1Tuple.small_norm_retained_gap hK phi (fun i => a (j5 i)) hsecond
    (hmon.comp hmj5) hN8 hB hcase 48 (19/200) 15 hrow
  have hCgap : A^2*T^5/S^2 < C := hCdata.2
  have hDgap : A^2*C^5/S^2 < D := hDdata.2
  have hcommon := coherent_retained_mixed_common_sizes A S T C hA hS3 hST hAT48 hCgap
  have hC1000 : 1000 < C := hcommon.1
  have hC0 : 0 < C := by linarith only [hC1000]
  have hD0 : 0 < D := hC0.trans_le hCD
  have hC16 := coherent_retained_mixed_first_terminal_large A B S T C
    hA hB3 hS0 hBS hST hfront hCgap
  have hterminal := coherent_retained_mixed_four_terminal_sizes A B S T C D
    hA hB3 hS0 hT0 hST (hST.trans hTC) hC1000 hC16 hDgap
  let eta : ℂ := (f (a 4)*f (a 5))^(1/2 : ℂ)
  let Z := ‖coherentTerminalRoot (f (a 4)) (f (a 5)) eta‖
  let L := coherentQuotientForm v (coherentVandermonde4 v) (f (a 4)) (f (a 5)) eta
  have heta : eta^2 = f (a 4)*f (a 5) := coherent_cpow_half_sq _
  have hf : Function.Injective f := by
    intro x y hxy
    apply NumberField.RingOfIntegers.ext
    exact phi.injective hxy
  have hv : Function.Injective v := hf.comp hb.1
  have hforms := coherent_direct_four v hv (f (a 4)) (f (a 5)) eta
    (by change 1 ≤ A; linarith only [hA]) hAB hBS hST hTC hC1000.le hterminal.1.le heta
  have hnonzero : L ≠ 0 := by
    intro hz
    have hh : D < 17*A*B*S*T*C^3 := (hforms.2 hz).2
    exact lt_asymm hh hterminal.2
  let Tup : Finset (𝓞 K) := Finset.univ.image a
  have hmem (i : Fin 6) : a i ∈ Tup :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hTup : IsD1 Tup := by
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha.2.1 i
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ha.2.2 i j (fun hij => hxy (congrArg a hij))
  have hbm (i : Fin 4) : b i ∈ Tup := hmem (i4 i)
  have hbp (i : Fin 4) : b i ≠ a 4 := ha.1.ne (by fin_cases i <;> decide)
  have hbq (i : Fin 4) : b i ≠ a 5 := ha.1.ne (by fin_cases i <;> decide)
  have hdelta : phi ((coherentVandermonde4 b : 𝓞 K) : K) = coherentVandermonde4 v := by
    change f (coherentVandermonde4 b) = coherentVandermonde4 v
    simp [coherentVandermonde4,v]
  have hnonzero' : coherentQuotientForm (fun i => phi (b i : K))
      (phi ((coherentVandermonde4 b : 𝓞 K) : K)) (phi (a 4 : K)) (phi (a 5 : K)) eta ≠ 0 := by
    rw [hdelta]
    exact hnonzero
  have hlow := full_ring_coherent_four_one_le_norm hK phi hTup
    (hmem 4) (hmem 5) (ha.1.ne (by decide)) b hb.1 hbm hbp hbq eta heta hnonzero'
  rw [hdelta] at hlow
  have hPQ : 4000 < C*D := by
    have hh := mul_le_mul_of_nonneg_left hCD hC0.le
    nlinarith only [hh,hC1000,sq_nonneg (C-1000)]
  have hroots := coherent_terminal_root_norm_sq_bounds (f (a 4)) (f (a 5)) eta
    (norm_pos_iff.mp hC0) (norm_pos_iff.mp hD0) heta hPQ
  have hZ : 0 < Z := by
    have hz0 : 0 ≤ Z := norm_nonneg _
    have hh : 0 < (3999/4000 : ℝ)*C*D := by positivity
    nlinarith only [hz0,hh,hroots.1]
  have hupper : ‖L‖ < 13*B*S^2*T^3/Z+(49/50 : ℝ)*S*T^2*Z/(A*C^4) := by
    calc
      ‖L‖ < 13*B*S^2*T^3/Z+49*S*T^2*Z/(50*A*C^4) := hforms.1
      _ = _ := by ring
  have hfinal := retained_mixed_four_start_scalar_gap A B S T C D Z ‖L‖
    hA hB3 hS0 hT0 (hST.trans hTC) hTC hC1000 hZ hC16 hDgap
    hroots.1 hroots.2 hlow hupper
  exact ⟨hCgap,hDgap,hfinal,hC1000,hcommon.2.1,hcommon.2.2,hC16,hterminal.1⟩

end D1Bound5
end
