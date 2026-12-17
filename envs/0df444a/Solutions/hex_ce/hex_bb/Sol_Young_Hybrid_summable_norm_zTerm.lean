-- Prove2me | solution 1 for Young.Hybrid.summable_norm_zTerm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:02:38.642292+00:00
-- url     : https://prove2.me/submissions/42c605d1-f436-48dd-80c9-b75cc06006d4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_c9.hex_5a.Thm_Young_Hybrid_norm_natCast_sub_one
import Theorems.hex_04.hex_09.Thm_Young_Hybrid_pow_card_primeFactors_le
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



















/-! ### The coefficients and the finite correction factors -/











theorem norm_zLoc_le {c d p : ℕ} (hp : p.Prime) : ‖zLoc c d p‖ ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold zLoc
  split_ifs
  · simp
  · simp
  · rw [norm_div, norm_natCast_sub_one hp, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    linarith

theorem norm_zCoef_le {c d n : ℕ} : ‖zCoef c d n‖ ≤ 2 ^ n.primeFactors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zCoef]
  rw [zCoef, ArithmeticFunction.prodPrimeFactors_apply hn, norm_prod, ← prod_const]
  exact Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun p hp ↦
    norm_zLoc_le (Nat.prime_of_mem_primeFactors hp)



























/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem solution {c d : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n ↦ ‖zTerm c d s n‖ := by
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le (B := 2) (ε := (s.re - 1) / 2) (by norm_num)
    (by linarith)
  have hsum : Summable fun n : ℕ ↦ K * (n : ℝ) ^ ((s.re - 1) / 2 - s.re) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left K
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zTerm, zCoef]
    have : (0 : ℝ) ^ ((s.re - 1) / 2 - s.re) = 0 :=
      Real.zero_rpow (by linarith)
    rw [this, mul_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [zTerm, norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
  calc ‖zCoef c d n‖ * (n : ℝ) ^ (-s.re) ≤ K * (n : ℝ) ^ ((s.re - 1) / 2) * (n : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (norm_zCoef_le.trans (hKb n hn)) (by positivity)
    _ = K * (n : ℝ) ^ ((s.re - 1) / 2 - s.re) := by
        rw [sub_eq_add_neg _ s.re, Real.rpow_add hn0]; ring
