-- Prove2me | solution 1 for Young.Hybrid.norm_shiftH_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:20:59.223473+00:00
-- url     : https://prove2.me/submissions/6e5e6709-abe5-41a1-ba21-7b5cd650b6dc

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
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_b3.hex_2b.Thm_Young_Hybrid_norm_piece_le
import Theorems.hex_27.hex_aa.Thm_Young_Hybrid_one_le_of_mem_moduliW
import Theorems.hex_fd.hex_c0.Thm_Young_Hybrid_shiftH_eq
import Mathlib

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid











open scoped Classical in
theorem kappa_ne_zero {Q Y ε : ℝ} {k r : ℕ} {y : ℝ} {c : ℕ} (h : kappa Q Y ε k r y c ≠ 0) :
    ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k := by
  unfold kappa at h
  by_contra h'
  exact h (if_neg h')





open scoped Classical in
theorem kappa_eq_zero_of_lt {Q Y ε : ℝ} {k r : ℕ} {y : ℝ} {c : ℕ} (hc : 1 ≤ c) (hr : Y < r) :
    kappa Q Y ε k r y c = 0 := by
  by_contra h
  have h1 := (kappa_ne_zero h).1
  have : (r : ℝ) ≤ ((c * r : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  linarith













end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Pointwise bound for `H(y)`.** -/
theorem solution (w : YWeight) {Q T N Y ε B D K K₃ : ℝ} {k : ℕ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (hk : 1 ≤ k) (hε : 0 < ε) (hYQ : Y ≤ 2 * Q) (hD0 : 0 ≤ D)
    (α : ℕ × ℕ → ℂ) (y : ℝ) (hκ : ∀ r c, ‖kappa Q Y ε k r y c‖ ≤ K)
    (hD : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Y → (∀ p, p.Prime → p ∣ r → p ∣ k) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
        YoungBound allΘ (2 ^ j) (r * k) U N D)
    (hsep : ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2) ≤ K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2) :
    ‖shiftH w Q T N Y ε k α y‖ ≤
      ∑ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) *
        (K * B * (3 / 2 * D * (K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2))) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  rw [shiftH_eq w (by omega) hε α y]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
  have hr1 := one_le_of_mem_moduliW hr
  refine (norm_sum_le _ _).trans ?_
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k
  swap
  · simp [hsm]
  by_cases hrY : (r : ℝ) ≤ Y
  swap
  · push Not at hrY
    have h0 : ∀ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 = 0 := fun x hx ↦
      kappa_eq_zero_of_lt (mem_allPrim.1 hx).1.1 hrY
    rw [if_neg (show ¬ ((r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k) from
      fun h ↦ (not_le.2 hrY) h.1), zero_mul]
    refine le_of_eq (sum_eq_zero fun S _ ↦ ?_)
    rw [sum_eq_zero fun x hx ↦ by rw [h0 x hx, zero_mul]]
    simp
  rw [if_pos (show (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k from ⟨hrY, hsm⟩)]
  have hφ : (0 : ℝ) < ((r * k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by positivity)
  set L : ℝ := ((Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) : ℝ)
  have hpt : ∀ S ∈ (primeBox k N).powerset,
      ‖((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
          ∏ p ∈ S, sepF (ε + y * Complex.I) p) *
        ∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
      ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
        (‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
            ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) := by
    intro S _
    have h := norm_piece_le w hT hB hk hr1 hrY hYQ hsm α S y (hκ r) (hD r hr1 hrY hsm)
    rw [if_pos hsm, norm_mul, norm_mul, Complex.norm_natCast]
    have h' : ‖∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
        L * (K * B * (3 / 2 * D * ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) / ((r * k).totient : ℝ) := by
      rw [le_div_iff₀ hφ, mul_comm]; exact h
    calc ((r * k : ℕ) : ℝ) * ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ‖∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖
        ≤ ((r * k : ℕ) : ℝ) * ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          (L * (K * B * (3 / 2 * D * ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) / ((r * k).totient : ℝ)) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by field_simp
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have hc : 0 ≤ ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) := by
    positivity
  calc ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
        ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
            ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)
      ≤ ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
          (K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2) := mul_le_mul_of_nonneg_left hsep hc
    _ = _ := by ring
