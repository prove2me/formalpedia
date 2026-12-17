-- Prove2me | solution 1 for Young.Hybrid.eProd_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:10.306972+00:00
-- url     : https://prove2.me/submissions/650adc1c-f419-482a-9858-ec6eb906175a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6c.hex_c7.Thm_Young_Hybrid_norm_eFac_sub_one_le
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



theorem summable_primes_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun p : Nat.Primes ↦ 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) :=
  (Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2

theorem continuous_eFac_sub_one (p : Nat.Primes) :
    Continuous fun s : ℂ ↦ ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  exact (continuous_neg.const_cpow (Or.inl hp0)).div_const _

theorem hasProdLocallyUniformlyOn_eFac {ε : ℝ} (hε : 0 < ε) :
    HasProdLocallyUniformlyOn (fun (p : Nat.Primes) (s : ℂ) ↦ eFac p s) eProd
      {s : ℂ | ε < s.re} := by
  have hopen : IsOpen {s : ℂ | ε < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun (p : Nat.Primes) (s : ℂ) ↦
      ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1)) hopen (summable_primes_rpow hε)
    (Eventually.of_forall fun p s hs ↦ by
      have := norm_eFac_sub_one_le p.2 (le_of_lt (show ε < s.re from hs))
      rwa [eFac, add_sub_cancel_left] at this)
    (fun p ↦ (continuous_eFac_sub_one p).continuousOn)
  exact this

theorem multipliable_eFac {s : ℂ} (hs : 0 < s.re) :
    Multipliable fun p : Nat.Primes ↦ eFac p s :=
  ((hasProdLocallyUniformlyOn_eFac (ε := s.re / 2) (by linarith)).hasProd
    (show s.re / 2 < s.re by linarith)).multipliable

theorem hasProd_eFac {s : ℂ} (hs : 0 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eFac p s) (eProd s) :=
  (multipliable_eFac hs).hasProd







/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/

theorem eFac_one {p : ℕ} (_hp : p.Prime) : eFac p 1 = 1 + 1 / ((p : ℂ) * ((p : ℂ) - 1)) := by
  rw [eFac, cpow_neg_one]
  field_simp

theorem natCast_cpow_neg_ofNat (p k : ℕ) : (p : ℂ) ^ (-(k : ℂ)) = ((p : ℂ) ^ k)⁻¹ := by
  rw [cpow_neg, cpow_natCast]



/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- **`P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.** -/
theorem solution : eProd 1 = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by
  have h6 : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  rw [eq_div_iff h6]
  have hA := (riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)).mul
    (hasProd_eFac (s := 1) (by norm_num))
  have hB := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).mul
    (riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num))
  rw [mul_comm (eProd 1)]
  refine hA.unique ?_
  convert hB using 1
  ext p
  have hp := p.2
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : ((p : ℕ) : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hp.one_lt.ne'
  have hp1' : ((p : ℕ) : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℕ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hq : ((p : ℕ) : ℂ) ^ 2 - (p : ℕ) + 1 ≠ 0 := by
    have : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 - (p : ℕ) + 1 := by nlinarith
    exact_mod_cast this.ne'
  rw [eFac_one hp,
    show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
    natCast_cpow_neg_ofNat, natCast_cpow_neg_ofNat, natCast_cpow_neg_ofNat]
  set P : ℂ := ((p : ℕ) : ℂ)
  have hgt : ∀ k : ℕ, k ≠ 0 → P ^ k - 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) < ((p : ℕ) : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hk
    rw [sub_ne_zero]
    simp only [P]
    exact_mod_cast this.ne'
  have key : ∀ k : ℕ, k ≠ 0 → (1 - (P ^ k)⁻¹)⁻¹ = P ^ k / (P ^ k - 1) := fun k hk ↦ by
    have := hgt k hk
    have h0 : P ^ k ≠ 0 := pow_ne_zero _ hp0
    field_simp
  rw [key 6 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)]
  have h6' := hgt 6 (by norm_num)
  have h2' := hgt 2 (by norm_num)
  have h3' := hgt 3 (by norm_num)
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2' h3')]
  field_simp
  ring
