-- Prove2me | solution 1 for Gambini2026.thm_hensel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:43:12.030207+00:00
-- url     : https://prove2.me/submissions/157988a3-f3bf-468f-97bd-184c229f1618

import Mathlib.NumberTheory.Padics.Hensel
import Theorems.hex_ec.hex_92.Thm_Gambini2026_lem_polynomial
import Theorems.hex_ce.hex_47.Thm_Gambini2026_lem_quadratic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.NumberTheory.ZetaValues

/-!
# Integral normalization for Gambini's Hensel problem

Uses the two proved Prove2Me lemmas on the Stirling polynomial.
The normalization is P(pX) = p² X F(X). The polynomial F has integral
p-adic coefficients and reduces to a linear polynomial with unit coefficients.
-/
noncomputable section
namespace GambiniNormalization
open Polynomial hiding bernoulli
open Gambini2026

private lemma signB (m : ℕ) (hm : 0 < m) :
    0 < (-1 : ℚ)^(m+1) * bernoulli (2*m) := by
  have h := hasSum_zeta_nat hm.ne'
  have ht := h.summable.tsum_pos (fun i => by positivity) 1 (by simp)
  rw [h.tsum_eq] at ht
  have hpos : 0 < (-1 : ℝ)^(m+1) * (bernoulli (2*m) : ℝ) := by
    have e : 0 < ((-1 : ℝ)^(m+1) * (bernoulli (2*m) : ℝ)) *
        (2^(2*m-1) * Real.pi^(2*m) / (Nat.factorial (2*m) : ℝ)) := by
      rw [← mul_div_assoc, show (-1 : ℝ)^(m+1) * (bernoulli (2*m) : ℝ) * (2^(2*m-1) * Real.pi^(2*m)) = (-1 : ℝ)^(m+1) * 2^(2*m-1) * Real.pi^(2*m) * (bernoulli (2*m) : ℝ) by ring]
      exact ht
    exact pos_of_mul_pos_left e (by positivity)
  exact_mod_cast hpos

private lemma pair_pos (m i : ℕ) (hi : 1 ≤ i) (hi' : i < 2*m) (he : Even i) :
    0 < (-1 : ℚ)^m * (bernoulli i * bernoulli (2*m-i) / (i * (((2*m : ℕ) : ℚ) - i))) := by
  obtain ⟨j,hj⟩ := he
  have ht := mul_pos (signB j (by omega)) (signB (m-j) (by omega))
  rw [mul_mul_mul_comm, ← pow_add, show j+1+(m-j+1) = m+2 by omega,
    pow_add, show (-1 : ℚ)^2 = 1 by norm_num, mul_one, show 2*j=i by omega,
    show 2*(m-j)=2*m-i by omega] at ht
  rw [← Nat.cast_sub hi'.le, ← mul_div_assoc]
  exact div_pos ht (mul_pos (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast Nat.sub_pos_of_lt hi'))

/-- The valuation of zero is defined to be zero, so the slope needs a separate proof. -/
theorem beta_ne (k : ℕ) (he : Even k) (hk : 4 ≤ k) : betaK k ≠ 0 := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  subst k
  unfold betaK
  apply mul_ne_zero (by norm_num)
  apply right_ne_zero_of_mul (a := (-1 : ℚ)^m)
  apply ne_of_gt
  rw [Finset.mul_sum]
  apply Finset.sum_pos'
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    rcases Nat.even_or_odd i with h|h
    · exact (pair_pos m i hl (by omega) h).le
    · by_cases hi1 : i = 1
      · have ho : Odd (2*m-i) := ⟨m-1, by omega⟩
        simp [bernoulli_eq_zero_of_odd ho (by omega)]
      · simp [bernoulli_eq_zero_of_odd h (by omega)]
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
      pair_pos m 2 (by decide) (by omega) even_two⟩

variable {p : ℕ} [Fact p.Prime]

private lemma integral (x : ℚ) (hx : 0 ≤ padicValRat p x) :
    ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
  exact hx

private lemma unitLift (x : ℚ) (hx : x ≠ 0) (hv : padicValRat p x = 0) :
    ∃ u : ℤ_[p], (u : ℚ_[p]) = x ∧ IsUnit u := by
  let u : ℤ_[p] := ⟨x, integral x hv.ge⟩
  refine ⟨u, rfl, ?_⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]
  change ‖(x : ℚ_[p])‖ = 1
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hx),
    Padic.valuation_ratCast, hv, neg_zero, zpow_zero]

private lemma liftPoly (Q : ℚ[X]) (h : ∀ i, 0 ≤ padicValRat p (Q.coeff i)) :
    ∃ R : ℤ_[p][X], R.map (algebraMap ℤ_[p] ℚ_[p]) = Q.map (Rat.castHom ℚ_[p]) := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro i
  rw [coeff_map]
  exact ⟨⟨_, integral _ (h i)⟩, rfl⟩

/-- The integral polynomial has the form u + vX + pX²R(pX). -/
def normalized (u v : ℤ_[p]) (R : ℤ_[p][X]) : ℤ_[p][X] :=
  C u + C v * X + C (p : ℤ_[p]) * X^2 * R.comp (C (p : ℤ_[p]) * X)

theorem reduction (u v : ℤ_[p]) (R : ℤ_[p][X]) :
    (normalized u v R).map PadicInt.toZMod =
      C (PadicInt.toZMod u) + C (PadicInt.toZMod v) * X := by
  simp [normalized]

private lemma split3 (P : ℚ[X]) (k : ℕ) (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = alphaK k) (h2 : P.coeff 2 = betaK k) :
    P = ((P.divX.divX.divX * X + C (betaK k)) * X + C (alphaK k)) * X := by
  have a := divX_mul_X_add P
  have b := divX_mul_X_add P.divX
  have c := divX_mul_X_add P.divX.divX
  simp only [coeff_divX, zero_add, h0, h1, h2, map_zero, add_zero] at a b c
  rw [c, b, a]

private lemma scaled (P : ℚ[X]) (k : ℕ) (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = alphaK k) (h2 : P.coeff 2 = betaK k)
    (u v : ℤ_[p]) (R : ℤ_[p][X])
    (hu : (u : ℚ_[p]) = ((alphaK k / p : ℚ) : ℚ_[p]))
    (hv : (v : ℚ_[p]) = (betaK k : ℚ_[p]))
    (hr : R.map (algebraMap ℤ_[p] ℚ_[p]) = P.divX.divX.divX.map (Rat.castHom ℚ_[p])) :
    (P.map (Rat.castHom ℚ_[p])).comp (C (p : ℚ_[p]) * X) =
      C (p : ℚ_[p])^2 * X * (normalized u v R).map (algebraMap ℤ_[p] ℚ_[p]) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ha : (alphaK k : ℚ_[p]) = (p : ℚ_[p]) * u := by
    rw [hu, Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ hp]
  conv_lhs => rw [split3 P k h0 h1 h2]
  simp only [normalized, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, map_comp, mul_comp, add_comp, X_comp, C_comp,
    hr, PadicInt.algebraMap_apply, PadicInt.coe_natCast, (show ∀ x : ℚ, Rat.castHom ℚ_[p] x = (x : ℚ_[p]) from fun _ => rfl), ha, hv, map_mul]
  ring

/-- The witnesses needed by the lifting argument. -/
structure Data (p : ℕ) [Fact p.Prime] (k : ℕ) where
  P : ℚ[X]
  u : ℤ_[p]
  v : ℤ_[p]
  R : ℤ_[p][X]
  repr : ∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N-k)
  const_eq : (u : ℚ_[p]) = ((alphaK k / p : ℚ) : ℚ_[p])
  slope_eq : (v : ℚ_[p]) = (betaK k : ℚ_[p])
  const_unit : IsUnit u
  slope_unit : IsUnit v
  identity : (P.map (Rat.castHom ℚ_[p])).comp (C (p : ℚ_[p]) * X) =
    C (p : ℚ_[p])^2 * X * (normalized u v R).map (algebraMap ℤ_[p] ℚ_[p])

/-- Construct the normalized Stirling polynomial from the mission hypotheses. -/
theorem construct (p : ℕ) [Fact p.Prime] (k : ℕ) (hke : Even k) (hk4 : 4 ≤ k)
    (hkp : k+3 ≤ p) (hB : padicValRat p (bernoulli k) = 1)
    (hβ : padicValRat p (betaK k) = 0) : Nonempty (Data p k) := by
  have hp := (Fact.out : p.Prime)
  have hk : 1 ≤ k := by omega
  obtain ⟨P, _, hP, _, _, he, _⟩ := lem_polynomial k hk
  obtain ⟨hq, hi⟩ := lem_quadratic k hk P hP
  obtain ⟨h1,h2⟩ := hq hke hk4
  have h0 := (he hke).1
  have hn : bernoulli k ≠ 0 := by
    intro e
    simp [e] at hB
  have hkn : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha : alphaK k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) hkn
  have hva : padicValRat p (alphaK k / p) = 0 := by
    have hnd : ¬ p ∣ k := fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h)
    rw [padicValRat.div ha hpn, alphaK, padicValRat.div (neg_ne_zero.mpr hn) hkn,
      padicValRat.neg, hB, padicValRat.self hp.one_lt, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hnd]
    norm_num
  obtain ⟨u,hu,hu'⟩ := unitLift _ (div_ne_zero ha hpn) hva
  obtain ⟨v,hv,hv'⟩ := unitLift _ (beta_ne k hke hk4) hβ
  obtain ⟨R,hr⟩ := liftPoly (p := p) P.divX.divX.divX (by
    intro i
    simp only [coeff_divX]
    exact hi p hp (by omega) _)
  exact ⟨⟨P,u,v,R,hP,hu,hv,hu',hv',scaled P k h0 h1 h2 u v R hu hv hr⟩⟩

namespace Data
variable {k : ℕ} (d : Data p k)

def F : ℤ_[p][X] := normalized d.u d.v d.R

theorem mod_p : d.F.map PadicInt.toZMod =
    C (PadicInt.toZMod d.u) + C (PadicInt.toZMod d.v) * X :=
  reduction _ _ _

theorem derivative_mod_p : (derivative d.F).map PadicInt.toZMod =
    C (PadicInt.toZMod d.v) := by
  rw [← derivative_map, d.mod_p]
  simp

theorem reduced_slope_ne : PadicInt.toZMod d.v ≠ 0 :=
  (d.slope_unit.map PadicInt.toZMod).ne_zero

theorem reduced_constant_ne : PadicInt.toZMod d.u ≠ 0 :=
  (d.const_unit.map PadicInt.toZMod).ne_zero

theorem stirling (a : ℕ) (ha : k < p*a) :
    (Nat.stirlingFirst (p*a) (p*a-k) : ℚ_[p]) =
    (p : ℚ_[p])^2 * a * ((d.F.eval (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
  have h := congrArg (Polynomial.eval (a : ℚ_[p])) d.identity
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_pow] at h
  have e : (p : ℚ_[p])*a = Rat.castHom ℚ_[p] ((p*a : ℕ) : ℚ) := by
    change _ = (((p*a : ℕ) : ℚ) : ℚ_[p])
    push_cast
    rfl
  rw [e, eval_map_apply, d.repr _ ha] at h
  have ea : (a : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (a : ℤ_[p]) := by simp
  rw [ea, eval_map_apply, ← ea] at h
  change (((Nat.stirlingFirst (p*a) (p*a-k) : ℚ) : ℚ_[p])) = _ at h
  rw [Rat.cast_natCast] at h
  exact h

end Data
end GambiniNormalization

end


noncomputable section
namespace GambiniNormalization
open Polynomial Gambini2026
variable {p k : ℕ} [Fact p.Prime]

private lemma small (x : ℤ_[p]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private lemma unit_of_red {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h ((small x).mp (PadicInt.not_isUnit_iff.mp hn))

namespace Data
variable (d : Data p k)

theorem lift_root : ∃ z : ℤ_[p], d.F.eval z = 0 ∧ IsUnit z ∧
    ‖(z : ℚ_[p]) * (betaK k : ℚ_[p]) + ((alphaK k / p : ℚ) : ℚ_[p])‖ < 1 := by
  obtain ⟨w, hw⟩ := d.slope_unit
  let a : ℤ_[p] := -(↑w⁻¹ * d.u)
  have he : d.u + d.v*a = 0 := by
    unfold a
    rw [← hw, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
  have hl (x : ℤ_[p]) : PadicInt.toZMod (d.F.eval x) =
      PadicInt.toZMod (d.u + d.v*x) := by
    rw [← eval_map_apply, d.mod_p, eval_add, eval_mul, eval_C, eval_C, eval_X,
      map_add, map_mul]
  have hd : ‖d.F.derivative.eval a‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    apply unit_of_red
    rw [← eval_map_apply, d.derivative_mod_p, eval_C]
    exact d.reduced_slope_ne
  have hh : ‖d.F.aeval a‖ < ‖d.F.derivative.aeval a‖ ^ 2 := by
    rw [coe_aeval_eq_eval, hd, one_pow, small, hl, he, map_zero]
  obtain ⟨z,hz,_⟩ := hensels_lemma hh
  rw [coe_aeval_eq_eval] at hz
  have hred := hl z
  rw [hz, map_zero] at hred
  refine ⟨z,hz,unit_of_red ?_,?_⟩
  · intro h
    rw [map_add, map_mul, h, mul_zero, add_zero] at hred
    exact d.reduced_constant_ne hred.symm
  · have h := (small _).mpr hred.symm
    rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_mul, d.const_eq, d.slope_eq,
      add_comm, mul_comm] at h
    exact h

theorem difference (x y : ℤ_[p]) :
    ∃ w : ℤ_[p], IsUnit w ∧ d.F.eval x - d.F.eval y = (x-y)*w := by
  let T := X^2 * d.R.comp (C (p : ℤ_[p]) * X)
  obtain ⟨q,hq⟩ := sub_dvd_eval_sub x y T
  refine ⟨d.v + p*q,unit_of_red ?_,?_⟩
  · simpa using d.reduced_slope_ne
  · have hf (t : ℤ_[p]) : d.F.eval t = d.u + d.v*t + p*T.eval t := by
      unfold F normalized T
      rw [mul_assoc (C (p : ℤ_[p]))]
      simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [hf, hf, mul_add, show (x-y)*((p : ℤ_[p])*q) = p*((x-y)*q) by ring, ← hq]
    ring
end Data

private lemma stirling_pos (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    0 < Nat.stirlingFirst n m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n+1
    · rw [h, Nat.stirlingFirst_self]; decide
    rw [Nat.stirlingFirst_succ_left _ _ hm.ne']
    exact Nat.add_pos_left (Nat.mul_pos (by omega) (ih m hm (by omega))) _

private lemma unit_val {u : ℤ_[p]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨w,rfl⟩ := hu
  have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

private lemma nat_val (p : ℕ) [Fact p.Prime] (a : ℕ) :
    (a : ℤ_[p]).valuation = padicValNat p a := by
  rw [PadicInt.valuation, PadicInt.coe_natCast, Padic.valuation_natCast, Int.toNat_natCast]

def prediction (k : ℕ) (z : ℤ_[p]) : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    padicValNat p (Nat.stirlingFirst (p*a) (p*a-k)) =
      2 + padicValNat p a + ((a : ℤ_[p])-z).valuation

theorem Data.formula (d : Data p k) (hk : k < p) (z : ℤ_[p]) (hz : d.F.eval z = 0) :
    prediction k z ∧ ∀ a : ℕ, 1 ≤ a → (a : ℤ_[p]) ≠ z := by
  suffices ∀ a : ℕ, 1 ≤ a →
      padicValNat p (Nat.stirlingFirst (p*a) (p*a-k)) =
        2 + padicValNat p a + ((a : ℤ_[p])-z).valuation ∧ (a : ℤ_[p]) ≠ z from
    ⟨fun a ha => (this a ha).1,fun a ha => (this a ha).2⟩
  intro a ha
  have hka := hk.trans_le (Nat.le_mul_of_pos_right p ha)
  let N := Nat.stirlingFirst (p*a) (p*a-k)
  have hn : (N : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stirling_pos _ _ (by omega : 0 < p*a-k) (by omega)).ne'
  obtain ⟨w,hw,he⟩ := d.difference a z
  rw [hz, sub_zero] at he
  have e : (N : ℤ_[p]) = (p : ℤ_[p])^2 * a * (((a : ℤ_[p])-z)*w) := by
    rw [← he]
    apply Subtype.ext
    rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast, PadicInt.coe_natCast, PadicInt.coe_natCast]
    exact d.stirling a hka
  have hd : (a : ℤ_[p])-z ≠ 0 := by
    intro h
    rw [h, zero_mul, mul_zero] at e
    exact hn e
  refine ⟨?_,sub_ne_zero.mp hd⟩
  have han : (a : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change padicValNat p N = _
  rw [← nat_val p N, e, mul_assoc, PadicInt.valuation_p_pow_mul _ _
    (mul_ne_zero han (mul_ne_zero hd hw.ne_zero)), PadicInt.valuation_mul han
      (mul_ne_zero hd hw.ne_zero), PadicInt.valuation_mul hd hw.ne_zero,
    unit_val hw, nat_val, add_zero, add_assoc]

private lemma formula_unique {z y : ℤ_[p]} (hz : IsUnit z)
    (hn : ∀ a : ℕ, 1 ≤ a → (a : ℤ_[p]) ≠ z)
    (fz : prediction k z) (fy : prediction k y) : y = z := by
  have h : ∀ x : ℤ_[p], x = 0 ∨ x = y ∨ ‖x-z‖ = ‖x-y‖ := by
    intro x
    refine PadicInt.denseRange_natCast.induction_on
      (p := fun t : ℤ_[p] => t = 0 ∨ t = y ∨ ‖t-z‖ = ‖t-y‖) x ?_ ?_
    · exact isClosed_singleton.union (isClosed_singleton.union
        (isClosed_eq (continuous_id.sub continuous_const |>.norm)
          (continuous_id.sub continuous_const |>.norm)))
    intro a
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    right
    by_cases hy : (a : ℤ_[p]) = y
    · exact Or.inl hy
    right
    have h1 : 1 ≤ a := by omega
    have hv := Nat.add_left_cancel ((fz a h1).symm.trans (fy a h1))
    rw [PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr (hn a h1)),
      PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hy), hv]
  rcases h z with h0 | he | he
  · exact (hz.ne_zero h0).elim
  · exact he.symm
  · rw [sub_self, norm_zero] at he
    exact (sub_eq_zero.mp (norm_eq_zero.mp he.symm)).symm

end GambiniNormalization
open GambiniNormalization Gambini2026
theorem solution (p : ℕ) [Fact p.Prime] (k : ℕ) (_hp : 7 ≤ p) (hke : Even k) (hk4 : 4 ≤ k)
    (hkp : k + 3 ≤ p) (hB : padicValRat p (bernoulli k) = 1) (hβ : padicValRat p (betaK k) = 0) :
    ∃! ξ : ℤ_[p], IsUnit ξ ∧
      ‖(ξ : ℚ_[p]) * (betaK k : ℚ_[p]) + ((alphaK k / p : ℚ) : ℚ_[p])‖ < 1 ∧
      ∀ a : ℕ, 1 ≤ a →
        padicValNat p (Nat.stirlingFirst (p * a) (p * a - k)) =
          2 + padicValNat p a + ((a : ℤ_[p]) - ξ).valuation := by
  obtain ⟨d⟩ := construct p k hke hk4 hkp hB hβ
  obtain ⟨z,hz,hu,hr⟩ := d.lift_root
  obtain ⟨hf,hn⟩ := d.formula (by omega) z hz
  exact ⟨z,⟨hu,hr,hf⟩,fun y hy => formula_unique hu hn hf hy.2.2⟩

