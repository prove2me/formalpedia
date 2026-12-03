-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appellEvalZeroOfBernstein
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T01:32:03.11331+00:00
-- url     : https://prove2.me/submissions/1e581724-dec4-4471-a4b6-430a2d5306b3

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

private lemma appell_coeff_formula {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hQ : B1.AppellPolynomialFamily μ Y n Q) :
    ∀ k : ℕ, k ≤ n →
      (∀ j : ℕ, k < j → (Q k).coeff j = 0) ∧
      (∀ j : ℕ, j ≤ k →
        (Q k).coeff j =
          ((Nat.factorial k : ℝ) / (Nat.factorial j : ℝ)) *
            ((Q (k - j)).eval 0 / (Nat.factorial (k - j) : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [hQ.1]
    constructor
    · intro j hj
      rw [Polynomial.coeff_one, if_neg (Nat.ne_of_gt hj)]
    · intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      simp [hQ.1]
  | succ k ih =>
    intro hk1
    have hk_lt : k < n := Nat.lt_of_succ_le hk1
    have ⟨hzero_k, hcoeff_k⟩ := ih (Nat.le_of_succ_le hk1)
    have hderiv : (Q (k + 1)).derivative = Polynomial.C (k + 1 : ℝ) * Q k := hQ.2.1 k hk_lt
    have hstep : ∀ j : ℕ,
        (Q (k + 1)).coeff (j + 1) = ((k + 1 : ℝ) / (j + 1 : ℝ)) * (Q k).coeff j := by
      intro j
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) hderiv
      rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at hc
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hmul : (Q (k + 1)).coeff (j + 1) * ((j : ℝ) + 1) = (k + 1 : ℝ) * (Q k).coeff j := by
        simpa [Nat.cast_add, Nat.cast_one] using hc
      field_simp [hj1]
      linarith
    constructor
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [hstep j, hzero_k j (by omega), mul_zero]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        have hf : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Polynomial.coeff_zero_eq_eval_zero]
        field_simp
      | succ j =>
        rw [hstep j, hcoeff_k j (by omega)]
        have hsub : k + 1 - (j + 1) = k - j := by omega
        rw [hsub]
        have hfk : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfj : (Nat.factorial (j + 1) : ℝ) = ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        have hfj0 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfkj0 : (Nat.factorial (k - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfk, hfj]
        field_simp [hj1, hfj0, hfkj0]

private lemma kaluza_nonpos (n : ℕ) (m q : ℕ → ℝ)
    (hm0 : m 0 = 1) (hq0 : q 0 = 1)
    (hm_pos : ∀ j : ℕ, j ≤ n → 0 < m j)
    (hlogconv : ∀ j : ℕ, 1 ≤ j → j < n → (m j) ^ 2 ≤ m (j - 1) * m (j + 1))
    (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ j ∈ Finset.range (k + 1), q (k - j) * m j = 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → q k ≤ 0 := by
  have hratio_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ n →
      m a / m (a - 1) ≤ m b / m (b - 1) := by
    intro a b ha hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 : m a / m (a - 1) ≤ m b / m (b - 1) := ih (by omega) (by omega)
        have hstep : m b / m (b - 1) ≤ m (b + 1) / m b := by
          have hlc := hlogconv b (by omega) (by omega)
          have hpos1 : 0 < m (b - 1) := hm_pos (b - 1) (by omega)
          have hpos2 : 0 < m b := hm_pos b (by omega)
          rw [div_le_div_iff₀ hpos1 hpos2]
          nlinarith
        exact h1.trans (by simpa using hstep)
  intro k hk1 hkn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have h1 := hrec 1 le_rfl hkn
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [Nat.sub_zero, Nat.sub_self, hm0, hq0, mul_one, one_mul] at h1
      have hm1 : 0 < m 1 := hm_pos 1 hkn
      linarith
    · let k' := k - 1
      have hk_eq : k = k' + 1 := by omega
      have hk'_pos : 1 ≤ k' := by omega
      have hrec_k := hrec k hk1 hkn
      have hrec_k' := hrec k' hk'_pos (by omega)
      let r : ℝ := m k / m k'
      have hmk'_pos : 0 < m k' := hm_pos k' (by omega)
      have hmk_eq : r * m k' = m k := div_mul_cancel₀ (m k) (ne_of_gt hmk'_pos)
      -- Peel j = 0 and j = k from hrec_k
      have hsplit_k :
          ∑ j ∈ Finset.range (k + 1), q (k - j) * m j =
          q k + (∑ j ∈ Finset.range k', q (k - (j + 1)) * m (j + 1)) + m k := by
        rw [Finset.sum_range_succ, Nat.sub_self, hq0, one_mul]
        congr 1
        rw [hk_eq, Finset.sum_range_succ', Nat.sub_zero, hm0, mul_one, add_comm]
      -- Peel j = k' from hrec_k'
      have hsplit_k' :
          ∑ j ∈ Finset.range (k' + 1), q (k' - j) * m j =
          (∑ j ∈ Finset.range k', q (k' - j) * m j) + m k' := by
        rw [Finset.sum_range_succ, Nat.sub_self, hq0, one_mul]
      rw [hsplit_k] at hrec_k
      rw [hsplit_k'] at hrec_k'
      have hqk_eq :
          q k = ∑ j ∈ Finset.range k', q (k' - j) * (r * m j - m (j + 1)) := by
        have hsub : (q k + (∑ j ∈ Finset.range k', q (k - (j + 1)) * m (j + 1)) + m k) -
            r * ((∑ j ∈ Finset.range k', q (k' - j) * m j) + m k') = 0 := by
          rw [hrec_k, hrec_k']; ring
        have hidx : ∀ j ∈ Finset.range k', k - (j + 1) = k' - j := fun j _ => by omega
        have hsum1 : ∑ j ∈ Finset.range k', q (k - (j + 1)) * m (j + 1) =
            ∑ j ∈ Finset.range k', q (k' - j) * m (j + 1) :=
          Finset.sum_congr rfl fun j hj => by rw [hidx j hj]
        rw [hsum1] at hsub
        have hdiff_sum :
            r * (∑ j ∈ Finset.range k', q (k' - j) * m j) -
            (∑ j ∈ Finset.range k', q (k' - j) * m (j + 1)) =
            ∑ j ∈ Finset.range k', q (k' - j) * (r * m j - m (j + 1)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hqk_eq]
      refine Finset.sum_nonpos fun j hj => ?_
      have hj_lt : j < k' := Finset.mem_range.mp hj
      have hq_le : q (k' - j) ≤ 0 := ih (k' - j) (by omega) (by omega) (by omega)
      have hcoef_nn : 0 ≤ r * m j - m (j + 1) := by
        have hrm := hratio_mono (j + 1) k (by omega) (by omega) hkn
        have hmj_pos : 0 < m j := hm_pos j (by omega)
        have hsub_eq : j + 1 - 1 = j := by omega
        have hsub_k : k - 1 = k' := rfl
        rw [hsub_eq, hsub_k] at hrm
        have hle : m (j + 1) ≤ r * m j := (div_le_iff₀ hmj_pos).mp hrm
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hq_le hcoef_nn

end Kyprianou.Ch09

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily μ Y n Q)
    (hBern : ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        Integrable (fun ω => (Y ω) ^ j) μ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∫ ω, (Y ω) ^ j ∂μ) =
          (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ)),
    (Q n).eval 0 ≤ 0 := by
  intro Ω _ μ _ Y n Q hn hQ hBern
  rcases hBern with ⟨ρ, hρ_le, hρ_int, hY_int, hmom⟩
  let q : ℕ → ℝ := fun k => (Q k).eval 0 / (Nat.factorial k : ℝ)
  let m : ℕ → ℝ := fun j => if j = 0 then 1 else ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ
  have hcoeff := Kyprianou.Ch09.appell_coeff_formula μ Y n Q hQ
  -- Recurrence: ∑ j ∈ range (k + 1), q (k - j) * m j = 0 for 1 ≤ k ≤ n
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ j ∈ Finset.range (k + 1), q (k - j) * m j = 0 := by
    intro k hk1 hkn
    have ⟨hzero_k, hcoeff_k⟩ := hcoeff k hkn
    have hdeg_lt : (Q k).natDegree < k + 1 := by
      by_cases h0 : Q k = 0
      · simp [h0]
      · have hle : (Q k).natDegree ≤ k := by
          by_contra hgt
          push Not at hgt
          have hlc : (Q k).coeff (Q k).natDegree = 0 := hzero_k _ hgt
          exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc
        omega
    have heval : ∀ y : ℝ, (Q k).eval y =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.factorial k : ℝ) / (Nat.factorial j : ℝ) * q (k - j)) * y ^ j := by
      intro y
      rw [Polynomial.eval_eq_sum_range' hdeg_lt]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcoeff_k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hint_zero : (∫ ω, (Q k).eval (Y ω) ∂μ) = 0 := (hQ.2.2 k hk1 hkn).2
    have hsum_int :
        (∫ ω, (Q k).eval (Y ω) ∂μ) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.factorial k : ℝ) / (Nat.factorial j : ℝ) * q (k - j)) *
            (∫ ω, (Y ω) ^ j ∂μ) := by
      simp_rw [heval]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine Integrable.const_mul ?_ _
        cases j with
        | zero => simp [integrable_const]
        | succ j => exact hY_int (j + 1) (by omega) (by omega)
    rw [hsum_int] at hint_zero
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((Nat.factorial k : ℝ) / (Nat.factorial j : ℝ) * q (k - j)) * (∫ ω, (Y ω) ^ j ∂μ) =
        (Nat.factorial k : ℝ) * (q (k - j) * m j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      cases j with
      | zero =>
        simp [m]
      | succ j =>
        rw [hmom (j + 1) (by omega) (by omega)]
        dsimp only [m]
        rw [if_neg (Nat.succ_ne_zero j)]
        have hfj : (Nat.factorial (j + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfj]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hint_zero
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp hint_zero).resolve_left hfk
  -- Nonnegativity of m j
  have hm_nonneg : ∀ j : ℕ, j ≤ n → 0 ≤ m j := by
    intro j _
    dsimp only [m]
    split_ifs
    · norm_num
    · refine setIntegral_nonneg measurableSet_Ici fun t ht => pow_nonneg ht _
  -- Log-convexity of m via quadratic discriminant
  have hlogconv : ∀ j : ℕ, 1 ≤ j → j < n → (m j) ^ 2 ≤ m (j - 1) * m (j + 1) := by
    intro j hj1 hjn
    have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * m (j - 1) + 2 * c * m j + m (j + 1) := by
      intro c
      have hint_j : IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ := hρ_int j hj1 (by omega)
      have hint_j1 : IntegrableOn (fun t : ℝ => t ^ (j + 1)) (Set.Ici 0) ρ :=
        hρ_int (j + 1) (by omega) (by omega)
      have hint_jm1 : IntegrableOn (fun t : ℝ => t ^ (j - 1)) (Set.Ici 0) ρ := by
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            simp only [Nat.add_sub_cancel, pow_zero]
            exact integrableOn_const (lt_of_le_of_lt hρ_le ENNReal.one_lt_top).ne
          | succ j'' =>
            exact hρ_int (j'' + 1) (by omega) (by omega)
      have hle_jm1 : (∫ t in Set.Ici (0 : ℝ), t ^ (j - 1) ∂ρ) ≤ m (j - 1) := by
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            simp only [Nat.add_sub_cancel, pow_zero, setIntegral_const, smul_eq_mul, mul_one, m,
              ↓reduceIte]
            exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hρ_le)
          | succ j'' =>
            simp [m]
      have hpoly_nn : 0 ≤ ∫ t in Set.Ici (0 : ℝ),
          (c ^ 2 * t ^ (j - 1) + 2 * c * t ^ j + t ^ (j + 1)) ∂ρ := by
        refine setIntegral_nonneg measurableSet_Ici fun t ht => ?_
        have hfact : c ^ 2 * t ^ (j - 1) + 2 * c * t ^ j + t ^ (j + 1) =
            t ^ (j - 1) * (c + t) ^ 2 := by
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          ring
        rw [hfact]
        exact mul_nonneg (pow_nonneg ht _) (sq_nonneg _)
      have hsplit : (∫ t in Set.Ici (0 : ℝ),
          (c ^ 2 * t ^ (j - 1) + 2 * c * t ^ j + t ^ (j + 1)) ∂ρ) =
          c ^ 2 * (∫ t in Set.Ici (0 : ℝ), t ^ (j - 1) ∂ρ) +
          2 * c * m j + m (j + 1) := by
        have h1 : IntegrableOn (fun t : ℝ => c ^ 2 * t ^ (j - 1)) (Set.Ici 0) ρ :=
          hint_jm1.const_mul _
        have h2 : IntegrableOn (fun t : ℝ => 2 * c * t ^ j) (Set.Ici 0) ρ :=
          hint_j.const_mul _
        have e1 := integral_add (h1.add h2) hint_j1
        have e2 := integral_add h1 h2
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const_mul, integral_const_mul]
        dsimp only [m]
        rw [if_neg (by omega : j ≠ 0), if_neg (by omega : j + 1 ≠ 0)]
      rw [hsplit] at hpoly_nn
      nlinarith [sq_nonneg c]
    by_cases h0 : m (j - 1) = 0
    · have hlin : ∀ c : ℝ, 0 ≤ 2 * c * m j + m (j + 1) := fun c => by
        have := hquad c; rw [h0, mul_zero, zero_add] at this; exact this
      have hmj0 : m j = 0 := by
        by_contra hne
        have htest := hlin (-(m (j + 1) + 1) / (2 * m j))
        have hcalc : 2 * (-(m (j + 1) + 1) / (2 * m j)) * m j + m (j + 1) = -1 := by
          field_simp [hne]; ring
        linarith
      rw [hmj0, h0, zero_pow two_ne_zero, zero_mul]
    · have hpos : 0 < m (j - 1) := lt_of_le_of_ne (hm_nonneg (j - 1) (by omega)) (Ne.symm h0)
      have htest := hquad (-(m j) / m (j - 1))
      have hcalc : (-(m j) / m (j - 1)) ^ 2 * m (j - 1) +
          2 * (-(m j) / m (j - 1)) * m j + m (j + 1) =
          (m (j - 1) * m (j + 1) - (m j) ^ 2) / m (j - 1) := by
        field_simp [ne_of_gt hpos]; ring
      rw [hcalc, div_nonneg_iff] at htest
      rcases htest with ⟨hnum, _⟩ | ⟨_, hneg⟩
      · linarith
      · linarith
  -- Case split on whether m 1 = 0
  by_cases hm1_zero : m 1 = 0
  · -- Degenerate case: m j = 0 for all 1 ≤ j ≤ n, hence q k = 0 for all 1 ≤ k ≤ n
    have hae0 : (fun t : ℝ => t) =ᵐ[ρ.restrict (Set.Ici 0)] 0 := by
      have hint1 : Integrable (fun t : ℝ => t) (ρ.restrict (Set.Ici 0)) := by
        exact (by simpa [pow_one] using hρ_int 1 le_rfl hn :
          IntegrableOn (fun t : ℝ => t) (Set.Ici 0) ρ)
      have hnn1 : 0 ≤ᵐ[ρ.restrict (Set.Ici 0)] fun t : ℝ => t :=
        ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ht
      have hint_eq : ∫ t, t ∂(ρ.restrict (Set.Ici 0)) = 0 := by
        simpa [m, pow_one] using hm1_zero
      exact (integral_eq_zero_iff_of_nonneg_ae hnn1 hint1).mp hint_eq
    have hm_all_zero : ∀ j : ℕ, 1 ≤ j → j ≤ n → m j = 0 := by
      intro j hj1 _
      dsimp only [m]
      rw [if_neg (by omega : j ≠ 0)]
      have hae_pow : (fun t : ℝ => t ^ j) =ᵐ[ρ.restrict (Set.Ici 0)] 0 := by
        filter_upwards [hae0] with t ht
        change t = 0 at ht
        simp [ht, zero_pow (by omega : j ≠ 0)]
      rw [integral_congr_ae hae_pow]; simp
    have hq_all_zero : ∀ k : ℕ, 1 ≤ k → k ≤ n → q k = 0 := by
      intro k hk1 hkn
      have hr := hrec k hk1 hkn
      rw [Finset.sum_range_succ'] at hr
      simp only [Nat.sub_zero, m, ↓reduceIte, mul_one] at hr
      have hrest : ∑ j ∈ Finset.range k, q (k - (j + 1)) * m (j + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk := Finset.mem_range.mp hj
        rw [hm_all_zero (j + 1) (by omega) (by omega), mul_zero]
      linarith
    have hqn : q n = 0 := hq_all_zero n hn le_rfl
    have heval_eq : (Q n).eval 0 = (Nat.factorial n : ℝ) * q n := by
      dsimp only [q]
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfn]
    rw [heval_eq, hqn, mul_zero]
  · -- Non-degenerate case: m j > 0 for all 0 ≤ j ≤ n, apply Kaluza's theorem!
    have hm_pos : ∀ j : ℕ, j ≤ n → 0 < m j := by
      intro j hjn
      induction j with
      | zero => simp [m]
      | succ j ih =>
        cases j with
        | zero => exact lt_of_le_of_ne (hm_nonneg 1 hjn) (Ne.symm hm1_zero)
        | succ j =>
          have hlc := hlogconv (j + 1) (by omega) (by omega)
          have hpos_mid : 0 < m (j + 1) := ih (by omega)
          have hpos_prev : 0 < m j := by
            have : j + 1 - 1 = j := by omega
            have h1 := hm_nonneg j (by omega)
            have h2 := hm_nonneg (j + 2) hjn
            by_contra hnot
            have hm0' : m j = 0 := le_antisymm (not_lt.mp hnot) h1
            rw [this, hm0', zero_mul] at hlc
            nlinarith
          have hsub : j + 1 - 1 = j := by omega
          rw [hsub] at hlc
          have hnn : 0 ≤ m (j + 2) := hm_nonneg (j + 2) hjn
          by_contra hnot
          have hm2 : m (j + 2) = 0 := le_antisymm (not_lt.mp hnot) hnn
          rw [hm2, mul_zero] at hlc
          nlinarith
    have hq_le : q n ≤ 0 :=
      Kyprianou.Ch09.kaluza_nonpos n m q rfl (by simp [q, hQ.1]) hm_pos hlogconv hrec n hn le_rfl
    have heval_eq : (Q n).eval 0 = (Nat.factorial n : ℝ) * q n := by
      dsimp only [q]
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfn]
    rw [heval_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hq_le
