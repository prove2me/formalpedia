-- Prove2me | solution 1 for Young.Hybrid.norm_eProd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:09.735256+00:00
-- url     : https://prove2.me/submissions/5eaba0cc-1720-4124-8d89-f018676f9d17

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6c.hex_c7.Thm_Young_Hybrid_norm_eFac_sub_one_le
import Theorems.hex_5c.hex_cd.Thm_Young_Hybrid_norm_tprod_le_exp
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







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- **`|P(s)| ≤ C_ε` on `Re s ≥ ε`.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, ε ≤ s.re → ‖eProd s‖ ≤ C := by
  refine ⟨Real.exp (∑' p : Nat.Primes, 2 * ((p : ℕ) : ℝ) ^ (-1 - ε)), fun s hs ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hb : ∀ p : Nat.Primes, ‖eFac p s - 1‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) :=
    fun p ↦ norm_eFac_sub_one_le p.2 hs
  have hsum : Summable fun p : Nat.Primes ↦ ‖eFac p s - 1‖ :=
    (summable_primes_rpow hε).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  have hP : HasProd (fun p : Nat.Primes ↦ 1 + (eFac p s - 1)) (eProd s) := by
    simpa using hasProd_eFac hs0
  refine (norm_tprod_le_exp hP hsum).trans (Real.exp_le_exp.2 ?_)
  exact hsum.tsum_le_tsum hb (summable_primes_rpow hε)
