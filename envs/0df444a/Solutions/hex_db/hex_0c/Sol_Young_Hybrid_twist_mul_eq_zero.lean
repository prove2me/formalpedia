-- Prove2me | solution 1 for Young.Hybrid.twist_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:44:19.022986+00:00
-- url     : https://prove2.me/submissions/d580ccc4-10fa-47d7-8ed1-ceab488ae2d1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
import Mathlib

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid













theorem coprime_of_char_ne_zero {q : ℕ} {χ : DirichletCharacter ℂ q} {n : ℕ} (h : χ n ≠ 0) :
    Nat.Coprime q n :=
  Nat.coprime_comm.1 (by by_contra h'; exact h (char_natCast_eq_zero χ h'))













end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- The term vanishes unless `(c, x₁x₂y₁y₂) = 1`. -/
theorem solution (A A' : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j)
    {u v : ℕ × ℕ} (h : ¬ Nat.Coprime x.1 (u.1 * u.2 * v.1 * v.2)) :
    twist A x u * conj (twist A' x v) = 0 := by
  unfold twist
  by_contra hne
  apply h
  have h1 : x.2 u.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
  have h2 : x.2 u.2 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have h3 : x.2 v.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have h4 : x.2 v.2 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (coprime_of_char_ne_zero h1) (coprime_of_char_ne_zero h2)) (coprime_of_char_ne_zero h3))
    (coprime_of_char_ne_zero h4)
