-- Prove2me | solution 1 for RamanujanNotebooks.entry_11_13
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-06T02:28:15.770861+00:00
-- url     : https://prove2.me/submissions/e1ca782b-d395-42ed-83f1-53240676ac42

import Mathlib
import Definitions.hex_18.hex_51.Def_RamanujanNotebooks_shared_hyp2F1
import Definitions.hex_1f.hex_d1.Def_RamanujanNotebooks_shared_hypPFQ

/-! Clausen's formula (Ramanujan's notebooks, entry 11.13).

The coefficient identity and its Wilf-Zeilberger style recurrence proof are ported from LeanPool
`LeanPool/Chudnovsky/Clausen.lean` (Copyright (c) 2026 Xuanji Li, Apache-2.0, commit
e679dff95f4c400c0470cfd24fae0fa7c65e3e6a): `clausen_coeff_general`, with its recurrence lemmas.
The analytic step (Cauchy product of absolutely convergent series) is ours. -/

namespace RamanujanNotebooks

open Nat Finset FormalMultilinearSeries

/-- Our shifted factorial agrees with Mathlib's `ascPochhammer` evaluation. -/
private lemma shiftedFactorial_eq_eval (a : ℂ) (k : ℕ) :
    shiftedFactorial a k = (ascPochhammer ℂ k).eval a := by
  induction k with
  | zero => simp [shiftedFactorial]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← ih, shiftedFactorial, prod_range_succ, shiftedFactorial]

/-- The `₃F₂` coefficient `(α)ₙ(β)ₙ(γ)ₙ / ((δ)ₙ(ε)ₙ n!)`, in the form LeanPool uses. -/
private noncomputable abbrev genCoeff (α β γ δ ε : ℂ) (n : ℕ) : ℂ :=
  (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval α * (ascPochhammer ℂ n).eval β *
    (ascPochhammer ℂ n).eval γ * ((ascPochhammer ℂ n).eval δ)⁻¹ *
    ((ascPochhammer ℂ n).eval ε)⁻¹

private theorem ordinary_coeff_rec (a b c : ℂ) (hc : ∀ k : ℕ, (k : ℂ) ≠ -c) (m : ℕ) :
    ((m : ℂ) + a) * ((m : ℂ) + b) * ordinaryHypergeometricCoefficient a b c m
      = ((m : ℂ) + 1) * ((m : ℂ) + c) * ordinaryHypergeometricCoefficient a b c (m + 1) := by
  have hpc : (ascPochhammer ℂ m).eval c ≠ 0 := fun hz0 => by
    rw [ascPochhammer_eval_eq_zero_iff] at hz0
    obtain ⟨k, _, hk⟩ := hz0; exact hc k hk
  have hfac : ((m ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hcadd : c + (m : ℂ) ≠ 0 := fun h => hc m (eq_neg_of_add_eq_zero_right h)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private theorem gen_coeff_rec (α β γ δ ε : ℂ)
    (hδ : ∀ k : ℕ, (k : ℂ) ≠ -δ) (hε : ∀ k : ℕ, (k : ℂ) ≠ -ε) (m : ℕ) :
    ((m : ℂ) + α) * ((m : ℂ) + β) * ((m : ℂ) + γ) * genCoeff α β γ δ ε m
      = ((m : ℂ) + 1) * ((m : ℂ) + δ) * ((m : ℂ) + ε) * genCoeff α β γ δ ε (m + 1) := by
  have hpd : (ascPochhammer ℂ m).eval δ ≠ 0 := fun hz0 => by
    rw [ascPochhammer_eval_eq_zero_iff] at hz0
    obtain ⟨k, _, hk⟩ := hz0; exact hδ k hk
  have hpe : (ascPochhammer ℂ m).eval ε ≠ 0 := fun hz0 => by
    rw [ascPochhammer_eval_eq_zero_iff] at hz0
    obtain ⟨k, _, hk⟩ := hz0; exact hε k hk
  have hfac : ((m ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hdadd : δ + (m : ℂ) ≠ 0 := fun h => hδ m (eq_neg_of_add_eq_zero_right h)
  have headd : ε + (m : ℂ) ≠ 0 := fun h => hε m (eq_neg_of_add_eq_zero_right h)
  simp only [genCoeff, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

/-- The general Clausen coefficient identity: the `n`-th Cauchy-product coefficient of
`(₂F₁(a, b; a+b+1/2; ·))²` equals the `n`-th coefficient of `₃F₂(2a, 2b, a+b; 2a+2b, a+b+1/2; ·)`.
Proved by a creative-telescoping (WZ) recurrence; both sides satisfy
`(n+1)(n+2a+2b)(n+a+b+1/2) xₙ₊₁ = (n+2a)(n+2b)(n+a+b) xₙ` with initial value `1`. -/
private theorem clausen_coeff (a b : ℂ)
    (h₁ : ∀ k : ℕ, (k : ℂ) ≠ -(a + b + 1 / 2)) (h₂ : ∀ k : ℕ, (k : ℂ) ≠ -(2 * a + 2 * b))
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
          ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k)
      = genCoeff (2 * a) (2 * b) (a + b) (2 * a + 2 * b) (a + b + 1 / 2) n := by
  set C : ℕ → ℂ := ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) with hCdef
  set D : ℕ → ℂ :=
    genCoeff (2 * a) (2 * b) (a + b) (2 * a + 2 * b) (a + b + 1 / 2) with hDdef
  set A : ℕ → ℂ :=
    fun m => ((m : ℂ) + 1) * ((m : ℂ) + (2 * a + 2 * b)) * ((m : ℂ) + (a + b + 1 / 2))
    with hAdef
  set B : ℕ → ℂ := fun m => ((m : ℂ) + 2 * a) * ((m : ℂ) + 2 * b) * ((m : ℂ) + (a + b)) with hBdef
  set g : ℕ → ℕ → ℂ :=
    fun m k => (-(k : ℂ) * (2 * a + 2 * b + 2 * (k : ℂ) - 1)
      * (2 * a + 2 * b - 2 * (k : ℂ) + 3 * (m : ℂ) + 2) / 2) * C k * C (m + 1 - k) with hgdef
  set E : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (m + 1), C k * C (m - k) with hEdef
  have C0 : C 0 = 1 := by simp [hCdef, ordinaryHypergeometricCoefficient, ascPochhammer_zero]
  have D0 : D 0 = 1 := by simp [hDdef, genCoeff, ascPochhammer_zero]
  have cc_rec : ∀ k : ℕ,
      ((k : ℂ) + 1) * ((k : ℂ) + (a + b + 1 / 2)) * C (k + 1)
        = ((k : ℂ) + a) * ((k : ℂ) + b) * C k :=
    fun k => (ordinary_coeff_rec a b (a + b + 1 / 2) h₁ k).symm
  have dd_rec : ∀ m : ℕ, B m * D m = A m * D (m + 1) := by
    intro m
    simp only [hBdef, hAdef, hDdef]
    exact gen_coeff_rec (2 * a) (2 * b) (a + b) (2 * a + 2 * b)
      (a + b + 1 / 2) h₂ h₁ m
  have per_term : ∀ (nn k : ℕ), k ≤ nn →
      A nn * (C k * C (nn + 1 - k)) - B nn * (C k * C (nn - k)) = g nn (k + 1) - g nn k := by
    intro nn k hk
    obtain ⟨m, rfl⟩ : ∃ m, nn = k + m := ⟨nn - k, by omega⟩
    have e1 : k + m + 1 - k = m + 1 := by omega
    have e2 : k + m - k = m := by omega
    have e3 : k + m + 1 - (k + 1) = m := by omega
    simp only [hgdef, hAdef, hBdef, e1, e2, e3]
    push_cast
    linear_combination
      ((2 * a + 2 * b + (k : ℂ) + 3 * (m : ℂ)) * C m) * cc_rec k
        + ((2 * a + 2 * b + 3 * (k : ℂ) + (m : ℂ)) * C k) * cc_rec m
  have gg_zero : ∀ nn : ℕ, g nn 0 = 0 := by intro nn; simp [hgdef]
  have gg_top : ∀ nn : ℕ, g nn (nn + 1) = -(A nn) * C (nn + 1) := by
    intro nn
    simp only [hgdef, hAdef, show nn + 1 - (nn + 1) = 0 by omega, C0, mul_one]
    push_cast
    ring
  have ee_rec : ∀ nn : ℕ, A nn * E (nn + 1) = B nn * E nn := by
    intro nn
    have tele : ∑ k ∈ Finset.range (nn + 1), (g nn (k + 1) - g nn k) = g nn (nn + 1) - g nn 0 :=
      Finset.sum_range_sub (g nn) (nn + 1)
    have key : ∑ k ∈ Finset.range (nn + 1),
        (A nn * (C k * C (nn + 1 - k)) - B nn * (C k * C (nn - k))) = g nn (nn + 1) - g nn 0 := by
      rw [← tele]
      exact Finset.sum_congr rfl fun k hk =>
        per_term nn k (by rw [Finset.mem_range, Nat.lt_succ_iff] at hk; exact hk)
    rw [Finset.sum_sub_distrib] at key
    have hmul1 : ∑ k ∈ Finset.range (nn + 1), A nn * (C k * C (nn + 1 - k))
        = A nn * ∑ k ∈ Finset.range (nn + 1), C k * C (nn + 1 - k) := by rw [Finset.mul_sum]
    have hmul2 : ∑ k ∈ Finset.range (nn + 1), B nn * (C k * C (nn - k))
        = B nn * ∑ k ∈ Finset.range (nn + 1), C k * C (nn - k) := by rw [Finset.mul_sum]
    rw [hmul1, hmul2, gg_zero, gg_top] at key
    have hee1 : (∑ k ∈ Finset.range (nn + 1), C k * C (nn + 1 - k)) = E (nn + 1) - C (nn + 1) := by
      have h : E (nn + 1) = (∑ k ∈ Finset.range (nn + 1), C k * C (nn + 1 - k)) + C (nn + 1) := by
        simp only [hEdef]
        rw [Finset.sum_range_succ, show nn + 1 - (nn + 1) = 0 by omega, C0, mul_one]
      rw [h]; ring
    have hee2 : (∑ k ∈ Finset.range (nn + 1), C k * C (nn - k)) = E nn := rfl
    rw [hee1, hee2] at key
    linear_combination key
  have ee0 : E 0 = 1 := by simp only [hEdef, zero_add, Finset.range_one, zero_tsub, C0, mul_one,
    Finset.sum_singleton]
  have hAne : ∀ nn : ℕ, A nn ≠ 0 := by
    intro nn
    simp only [hAdef]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero nn)
      (fun h => h₂ nn (by exact eq_neg_of_add_eq_zero_left h)))
      (fun h => h₁ nn (by exact eq_neg_of_add_eq_zero_left h))
  have ee_eq_dd : ∀ nn : ℕ, E nn = D nn := by
    intro nn
    induction nn with
    | zero => rw [ee0, D0]
    | succ nn ih =>
      have h1 := ee_rec nn
      have h2 := dd_rec nn
      rw [ih] at h1
      exact mul_left_cancel₀ (hAne nn) (h1.trans h2)
  exact ee_eq_dd n

/-- Absolute convergence of the `₂F₁` series for `‖x‖ < 1`. Mathlib's radius-one lemma needs all
three parameters to avoid the non-positive integers; if `a` or `b` is one of them the series
terminates and the radius is `⊤`. -/
private theorem coeff_norm_summable (a b c : ℂ) (hc : ∀ k : ℕ, (k : ℂ) ≠ -c) {x : ℂ}
    (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖ordinaryHypergeometricCoefficient a b c n * x ^ n‖ := by
  have hrad : 1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
    by_cases ha : ∃ k : ℕ, (k : ℂ) = -a
    · obtain ⟨k, hk⟩ := ha
      obtain rfl : a = -(k : ℂ) := by linear_combination hk
      rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    by_cases hb : ∃ k : ℕ, (k : ℂ) = -b
    · obtain ⟨k, hk⟩ := hb
      obtain rfl : b = -(k : ℂ) := by linear_combination hk
      rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    exact (ordinaryHypergeometricSeries_radius_eq_one ℂ a b c fun k =>
      ⟨fun h => ha ⟨k, h⟩, fun h => hb ⟨k, h⟩, hc k⟩).ge
  have hlt : (‖x‖₊ : ENNReal) < (ordinaryHypergeometricSeries ℂ a b c).radius :=
    lt_of_lt_of_le (by exact_mod_cast hx) hrad
  have hsum := (ordinaryHypergeometricSeries ℂ a b c).summable_norm_mul_pow hlt
  refine hsum.congr (fun n => ?_)
  simp only [ordinaryHypergeometricSeries, ofScalars_norm, norm_mul, norm_pow, coe_nnnorm]

/-- Clausen's formula with general parameters, in the `hypPFQ` form. -/
private theorem clausen_generic (a b : ℂ)
    (h₁ : ∀ k : ℕ, (k : ℂ) ≠ -(a + b + 1 / 2)) (h₂ : ∀ k : ℕ, (k : ℂ) ≠ -(2 * a + 2 * b))
    {x : ℂ} (hx : ‖x‖ < 1) :
    hyp2F1 a b (a + b + 1 / 2) x ^ 2 = hypPFQ [2 * a, 2 * b, a + b] [a + b + 1 / 2, 2 * a + 2 * b] x := by
  have hsum := coeff_norm_summable a b (a + b + 1 / 2) h₁ hx
  have hL : hyp2F1 a b (a + b + 1 / 2) x
      = ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * x ^ n := by
    unfold hyp2F1
    refine tsum_congr fun k => ?_
    simp only [shiftedFactorial_eq_eval, ordinaryHypergeometricCoefficient]
    ring
  rw [sq, hL, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum hsum]
  unfold hypPFQ
  refine tsum_congr fun n => ?_
  have hpow : ∀ k ∈ Finset.range (n + 1),
      ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * x ^ k *
        (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * x ^ (n - k))
        = ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
          ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * x ^ n := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hp : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk]
    linear_combination (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
      ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k)) * hp
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, clausen_coeff a b h₁ h₂ n]
  simp only [shiftedFactorial_eq_eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, genCoeff]
  ring

/-- **Clausen's formula** (Ramanujan's notebooks, entry 11.13). -/
theorem entry_11_13 (α β γ x : ℂ) (h : α + β + γ = 0)
    (hγ : ∀ w ∈ ([γ + 1 / 2, 2 * γ] : List ℂ), ∀ j : ℕ, w ≠ -(j : ℂ)) (hx : ‖x‖ < 1) :
    hyp2F1 (-α) (-β) (γ + 1 / 2) x ^ 2 = hypPFQ [-2 * α, -2 * β, γ] [γ + 1 / 2, 2 * γ] x := by
  have hγ' : γ = -α + -β := by linear_combination h
  subst hγ'
  have key := clausen_generic (-α) (-β)
    (fun k hk => hγ (-α + -β + 1 / 2) (by simp) k (by linear_combination hk))
    (fun k hk => hγ (2 * (-α + -β)) (by simp) k (by linear_combination hk)) hx
  rw [show (2 : ℂ) * -α + 2 * -β = 2 * (-α + -β) by ring, show (2 : ℂ) * -α = -2 * α by ring,
    show (2 : ℂ) * -β = -2 * β by ring] at key
  exact key

end RamanujanNotebooks

theorem solution (α β γ x : ℂ) (h : α + β + γ = 0)
    (hγ : ∀ w ∈ ([γ + 1 / 2, 2 * γ] : List ℂ), ∀ j : ℕ, w ≠ -(j : ℂ)) (hx : ‖x‖ < 1) :
    RamanujanNotebooks.hyp2F1 (-α) (-β) (γ + 1 / 2) x ^ 2 =
      RamanujanNotebooks.hypPFQ [-2 * α, -2 * β, γ] [γ + 1 / 2, 2 * γ] x :=
  RamanujanNotebooks.entry_11_13 α β γ x h hγ hx
