-- Prove2me | solution 1 for Young.Hybrid.smoothSum_le_sub
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:33.787997+00:00
-- url     : https://prove2.me/submissions/3ebec9cc-45e2-4d00-8f62-3bb2a0bc8a09

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_99.hex_3b.Thm_Young_Hybrid_continuous_lam1
import Theorems.hex_96.hex_cb.Thm_Young_Hybrid_smoothGP_mono
import Mathlib

/-!
# The conductor split `S ≤ S_∞ − S_{≤Y}` (Young's Section 5.2)

Write `q = r_k q'` with `r_k ∣ k^∞` the `k`-smooth part of `q` and `(q', k) = 1`
(`kPart`, `kCompl`). For `ψ mod qk` Young measures the size `cond_{q'}(ψ) · r_k`, where
`cond_{q'}(ψ) = (cond ψ, q')` is the conductor of the `q'`-component of `ψ` (`charSize`).
For primitive `ψ` this is `q`. Since `w(q/Q) = 0` unless `q > Q/4`, for `Y ≤ Q/4` the
primitive characters all have size `> Y`, so

`S ≤ S_{>Y} = S_∞ − S_{≤Y}` (`smoothSum_le_sub`),

where `S_∞` sums over all `ψ mod qk` and `S_{≤Y}` over those of size `≤ Y`.
-/

open Finset MeasureTheory

namespace Young.Hybrid





theorem kPart_mul_kCompl {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kPart q k * kCompl q k = q := by
  unfold kPart kCompl
  rw [prod_filter_mul_prod_filter_not]
  have := Nat.prod_factorization_pow_eq_self hq
  rwa [Finsupp.prod, Nat.support_factorization] at this



theorem kCompl_dvd {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kCompl q k ∣ q :=
  ⟨kPart q k, by rw [mul_comm, kPart_mul_kCompl hq]⟩





/-- Primitive characters mod `qk` have size `q`. -/
theorem charSize_of_isPrimitive {q k : ℕ} (hq : q ≠ 0) {ψ : DirichletCharacter ℂ (q * k)}
    (hψ : ψ.IsPrimitive) : charSize ψ = q := by
  unfold charSize
  rw [hψ, Nat.gcd_eq_right ((kCompl_dvd hq k).trans (dvd_mul_right q k)), mul_comm,
    kPart_mul_kCompl hq]





theorem continuous_smoothGP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (smoothGP w P Q T N α) := by
  unfold smoothGP
  refine (w.continuous.comp (continuous_abs.div_const T)).mul
    (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun ψ _ ↦ continuous_const.mul ?_))
  exact (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2

theorem integrable_smoothGP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) {Q T N : ℝ} (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) : Integrable (smoothGP w P Q T N α) := by
  refine (continuous_smoothGP w P Q T N α).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  have hw : w.w (|t| / T) = 0 := by
    by_contra h
    have := (w.supp _ h).2
    rw [div_lt_iff₀ hT] at this
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)] at this; linarith
    · rw [abs_of_pos (by linarith)] at this; linarith
  unfold smoothGP
  rw [hw, zero_mul]

theorem smoothSum_eq_P (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α = smoothSumP w (k := k) (fun _ ψ ↦ ψ.IsPrimitive) Q T N α := rfl

open scoped Classical in
/-- `S_P = S_∞ − S_{¬P}`. -/
theorem smoothGP_add_not (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothGP w P Q T N α t + smoothGP w (fun q ψ ↦ ¬ P q ψ) Q T N α t =
      smoothGP w (k := k) (fun _ _ ↦ True) Q T N α t := by
  unfold smoothGP
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [sum_filter_add_sum_filter_not]
  simp





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

/-- **The conductor split**: for `Y ≤ Q/4`, `S ≤ S_∞ − S_{≤Y}`, where `S_∞` sums over all
`ψ mod qk` and `S_{≤Y}` over the `ψ` of size `cond_{q'}(ψ) r_k ≤ Y`. -/
theorem solution (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hY : Y ≤ Q / 4) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α ≤ smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α -
      smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α := by
  rw [smoothSum_eq_P, le_sub_iff_add_le]
  unfold smoothSumP
  rw [← integral_add (integrable_smoothGP w _ hT α) (integrable_smoothGP w _ hT α)]
  refine integral_mono ((integrable_smoothGP w _ hT α).add (integrable_smoothGP w _ hT α))
    (integrable_smoothGP w _ hT α) fun t ↦ ?_
  rw [← smoothGP_add_not w (fun q ψ ↦ ¬ (charSize ψ : ℝ) ≤ Y)]
  simp only [not_not]
  refine add_le_add_left (smoothGP_mono w hQ (fun q hq ψ hψ ↦ ?_) T N α t) _
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hq
    linarith
  rw [charSize_of_isPrimitive hq0 hψ]
  linarith
