-- Prove2me | solution 1 for Kyprianou.Ch09.certificate_result_9_8_corrected
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T09:59:58.989329+00:00
-- url     : https://prove2.me/submissions/7cb6e247-fa52-4a15-9fab-717f31a40340

/-
  SOLUTION FILE — platform submission for the corrected Lemma 9.8 card
  `Kyprianou.Ch09.certificate_result_9_8_corrected` (Result 9.8 (corrected):
  Appell polynomial mean-value identity; Kyprianou 2006, p. 251 / PDF 259).

  Children are byte-identical to the kernel-checked AppellCore module
  (sha256 0be2e37e661e0f7845fe0155a1a99815235f1949805e0e159c80625601febd0e):
  sorry-free, axioms of the final theorem subseteq [propext,
  Classical.choice, Quot.sound]. Local parity: Lean v4.33.1 +
  Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

  `theorem solution` states the card at the concrete universe Type 0 so the
  target's universe parameter unifies (platform precedent: polymorphic
  solution declarations fail the type match with universe metavariables).
  The in-file corollary `certificate_result_9_8_corrected_published`
  consumes the published polynomial-form definition
  B1.AppellPolynomialFamily (Definitions.Def_Kyprianou_Ch09_SourceValues)
  verbatim — the donor interface for the open 9.6 / 9.7 / 9.9 / 9.10 cards.
-/
import Mathlib
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
set_option autoImplicit false
open Finset Polynomial MeasureTheory

namespace Kyprianou.Ch09

/-- `((n+1).choose (k+1)) * (k+1) = (n+1) * n.choose k`, at the `Nat` level. -/
private theorem chooseFactorNat (n k : Nat) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k :=
  (Nat.add_one_mul_choose_eq n k).symm

/-- Real-cast form of `chooseFactorNat`. -/
private theorem chooseFactor (n k : Nat) :
    (((n + 1).choose (k + 1) : Nat) : Real) * (((k + 1 : Nat) : Real))
      = (((n + 1 : Nat) : Real)) * (((n.choose k : Nat) : Real)) := by
  exact_mod_cast chooseFactorNat n k

/-- Appell shift identity on `Real` polynomials: for a `Q` family with
`Q 0 = 1` and derivative ladder `(Q (k+1))' = (k+1) * Q k` below `n`,
`Q n (x + y) = sum_k binom n k * x^k * (Q (n-k)) (y)`. -/
theorem appellShiftPoly {Q : Nat → Polynomial Real} {n : Nat}
    (h0 : Q 0 = 1)
    (hd : ∀ k : Nat, k < n → (Q (k + 1)).derivative = Polynomial.C (((k + 1 : Nat) : Real)) * Q k)
    (x y : Real) :
    (Q n).eval (x + y)
      = ∑ k ∈ range (n + 1), (((n.choose k : Nat) : Real)) * x ^ k * (Q (n - k)).eval y := by
  induction n generalizing x y with
  | zero =>
    simp [h0]
  | succ m ih =>
    have hdm : ∀ k : Nat, k < m →
        (Q (k + 1)).derivative = Polynomial.C (((k + 1 : Nat) : Real)) * Q k :=
      fun k hk => hd k (Nat.lt_succ_of_lt hk)
    set coef : Nat → Real := fun k =>
      (((m + 1).choose k : Nat) : Real) * (Q (m + 1 - k)).eval y with hcoef
    set p : Polynomial Real := (Q (m + 1)).comp (Polynomial.X + Polynomial.C y) with hpdef
    set q : Polynomial Real :=
      ∑ k ∈ range (m + 1 + 1), Polynomial.C (coef k) * Polynomial.X ^ k with hqdef
    -- IH in polynomial form: the shifted degree-m polynomial
    have hcomp : (Q m).comp (Polynomial.X + Polynomial.C y)
        = ∑ j ∈ range (m + 1),
            Polynomial.C (((m.choose j : Nat) : Real) * (Q (m - j)).eval y)
              * Polynomial.X ^ j := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih hdm t y, ← Polynomial.coe_evalRingHom t, map_sum, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    -- derivative of p
    have hdp : p.derivative
        = Polynomial.C (((m + 1 : Nat) : Real))
            * ((Q m).comp (Polynomial.X + Polynomial.C y)) := by
      rw [hpdef, Polynomial.derivative_comp, hd m (Nat.lt_succ_self m),
        Polynomial.derivative_X_add_C, one_mul]
      refine Polynomial.funext fun t => ?_
      simp [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X]
    -- derivative of q, termwise
    have hdq : q.derivative
        = ∑ k ∈ range (m + 1 + 1),
            Polynomial.C (coef k * ((k : Nat) : Real)) * Polynomial.X ^ (k - 1) := by
      rw [hqdef, Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul]
    -- shift the derivative sum: drop the k = 0 term (zero), reindex k+1
    have hre : (∑ k ∈ range (m + 1 + 1),
          Polynomial.C (coef k * ((k : Nat) : Real)) * Polynomial.X ^ (k - 1))
        = (∑ j ∈ range (m + 1),
          Polynomial.C (((m + 1 : Nat) : Real)
            * (((m.choose j : Nat) : Real) * (Q (m - j)).eval y)) * Polynomial.X ^ j) := by
      rw [sum_range_succ' (fun k : Nat =>
        Polynomial.C (coef k * ((k : Nat) : Real)) * Polynomial.X ^ (k - 1)) (m + 1)]
      have hzero : (Polynomial.C (coef 0 * ((0 : Nat) : Real))
          * Polynomial.X ^ (0 - 1)) = 0 := by
        simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjc : coef (j + 1) * ((j + 1 : Nat) : Real)
          = ((m + 1 : Nat) : Real) * (((m.choose j : Nat) : Real) * (Q (m - j)).eval y) := by
        simp only [hcoef]
        rw [show m + 1 - (j + 1) = m - j from by omega]
        linear_combination (eval y (Q (m - j))) * (chooseFactor m j)
      rw [hjc, Nat.add_sub_cancel]
    -- p and q agree: equal derivative, equal at 0
    have hpq : p - q = 0 := by
      have h1 : (p - q).derivative = 0 := by
        have hEq : p.derivative = q.derivative := by
          rw [hdp, hdq, hre, hcomp, mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← Polynomial.C_mul]
        rw [Polynomial.derivative_sub, hEq, sub_self]
      have hp0 : p.eval 0 = coef 0 := by
        rw [hpdef, Polynomial.eval_comp]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
        simp only [hcoef]
        rw [show ((m + 1).choose 0 : Nat) = 1 from by simp, Nat.cast_one, one_mul,
          Nat.sub_zero]
      have hq0 : q.eval 0 = coef 0 := by
        rw [hqdef, ← Polynomial.coe_evalRingHom 0, map_sum, Polynomial.coe_evalRingHom]
        rw [Finset.sum_eq_single 0
          (fun k _ hk => by
            have hk1 : k ≠ 0 := by omega
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, zero_pow hk1, mul_zero])
          (by simp)]
        simp [pow_zero]
      have h2 : (p - q).eval 0 = 0 := by rw [Polynomial.eval_sub, hp0, hq0, sub_self]
      have h3 : (p - q).natDegree = 0 := Polynomial.derivative_eq_zero.mp h1
      have h4 := Polynomial.eq_C_of_natDegree_eq_zero h3
      rw [h4, Polynomial.coeff_zero_eq_eval_zero, h2, Polynomial.C_0]
    -- conclude at x
    calc (Q (m + 1)).eval (x + y) = p.eval x := by
          rw [hpdef, Polynomial.eval_comp]
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      _ = q.eval x := by rw [sub_eq_zero.mp hpq]
      _ = ∑ k ∈ range (m + 1 + 1), coef k * x ^ k := by
          rw [hqdef, ← Polynomial.coe_evalRingHom x, map_sum, Polynomial.coe_evalRingHom]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
      _ = ∑ k ∈ range (m + 1 + 1),
            (((m + 1).choose k : Nat) : Real) * x ^ k * (Q (m + 1 - k)).eval y := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hcoef]
          ring

/-- Corrected Lemma 9.8 core: the translated mean-value identity for an
Appell polynomial family (exact `B1.AppellPolynomialFamily` hypothesis shape). -/
theorem appellMeanValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Real} {n : Nat} {Q : Nat → Polynomial Real}
    (h0 : Q 0 = 1)
    (hd : ∀ k : Nat, k < n → (Q (k + 1)).derivative = Polynomial.C (((k + 1 : Nat) : Real)) * Q k)
    (hc : ∀ k : Nat, 1 ≤ k → k ≤ n →
      Integrable (fun ω => (Q k).eval (Y ω)) P ∧
      (∫ ω : Ω, (Q k).eval (Y ω) ∂P) = 0)
    (x : Real) :
    (∫ ω : Ω, (Q n).eval (x + Y ω) ∂P) = x ^ n := by
  have shift : ∀ ω : Ω, (Q n).eval (x + Y ω)
      = ∑ k ∈ range (n + 1),
          (((n.choose k : Nat) : Real)) * x ^ k * (Q (n - k)).eval (Y ω) :=
    fun ω => appellShiftPoly h0 hd x (Y ω)
  have hint : ∀ k ∈ range (n + 1),
      Integrable
        (fun ω => (((n.choose k : Nat) : Real)) * x ^ k * (Q (n - k)).eval (Y ω)) P := by
    intro k hk
    have hkn : k ≤ n := by
      have hk' := Finset.mem_range.mp hk
      omega
    by_cases hz : n - k = 0
    · rw [hz, h0]
      simp only [Polynomial.eval_one, mul_one]
      exact integrable_const (((n.choose k : Nat) : Real) * x ^ k)
    · exact Integrable.const_mul ((hc (n - k) (by omega) (by omega)).1)
        (((n.choose k : Nat) : Real) * x ^ k)
  rw [integral_congr_ae (Filter.Eventually.of_forall shift), integral_finsetSum _ hint]
  rw [Finset.sum_eq_single n (fun k hk' hkne => ?_) (by simp)]
  · have hc0 : (n.choose n : Nat) = 1 := by simp
    rw [hc0, Nat.cast_one, one_mul, Nat.sub_self, h0]
    simp only [Polynomial.eval_one, mul_one]
    simp
  · have hkn : k < n := by
      have hkr := Finset.mem_range.mp hk'
      omega
    have hzi : (∫ ω : Ω, (Q (n - k)).eval (Y ω) ∂P) = 0 :=
      (hc (n - k) (by omega) (by omega)).2
    rw [integral_const_mul (((n.choose k : Nat) : Real) * x ^ k)
      (fun a => (Q (n - k)).eval (Y a)), hzi, mul_zero]

/-- Type-0 form consuming the PUBLISHED polynomial-family definition verbatim —
the exact interface the open cards 9.6 / 9.7 / 9.9 / 9.10 quantify over. -/
theorem certificate_result_9_8_corrected_published
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (n : ℕ) (hn : 1 ≤ n)
    (hYnonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hYmoment : Integrable (fun ω => (Y ω) ^ n) P)
    (Q : ℕ → Polynomial ℝ) (hQ : B1.AppellPolynomialFamily P Y n Q) (x : ℝ) :
    (∫ ω, (Q n).eval (x + Y ω) ∂P) = x ^ n := by
  unfold B1.AppellPolynomialFamily at hQ
  obtain ⟨h0, hd, hc⟩ := hQ
  have hd' : ∀ k : ℕ, k < n →
      (Q (k + 1)).derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * Q k := by
    intro k hk
    rw [show ((k + 1 : ℕ) : ℝ) = ((k : ℕ) + 1 : ℝ) from by simp]
    exact hd k hk
  exact appellMeanValue h0 hd' hc x

end Kyprianou.Ch09

/-- Platform solution theorem — the corrected card at concrete `Type` 0
(the target card's universe parameter unifies with 0). -/
theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (n : ℕ) (hn : 1 ≤ n)
    (hYnonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hYmoment : Integrable (fun ω => (Y ω) ^ n) P)
    (Q : ℕ → Polynomial ℝ)
    (hQ0 : Q 0 = 1)
    (hQd : ∀ k : ℕ, k < n →
      (Q (k + 1)).derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * Q k)
    (hQc : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      Integrable (fun ω => (Q k).eval (Y ω)) P ∧
      (∫ ω, (Q k).eval (Y ω) ∂P) = 0)
    (x : ℝ),
    (∫ ω, (Q n).eval (x + Y ω) ∂P) = x ^ n := by
  intro Ω _ P _ Y _ n _ _ _ Q hQ0 hQd hQc x
  exact Kyprianou.Ch09.appellMeanValue hQ0 hQd hQc x
