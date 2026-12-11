-- Prove2me | solution 1 for NotMicrocrypt.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:31:45.822235+00:00
-- url     : https://prove2.me/submissions/edaff9f8-3104-4e74-b6bc-9bf94b294a82

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators
open NotMicrocrypt

private lemma prodDist_sum {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (s : ℕ) :
    (∑ y, prodDist P s y) = (∑ x, P x) ^ s := by
  classical
  simpa [prodDist] using
    (Finset.sum_prod_piFinset (ι := Fin s) Finset.univ (fun _ : Fin s => P))

private lemma transcript_affinity {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : IsDist P) (hQ : IsDist Q) (s : ℕ) (y : Fin s → Ω) :
    Real.sqrt (prodDist P s y * prodDist Q s y) =
      prodDist (fun x => Real.sqrt (P x * Q x)) s y := by
  unfold prodDist
  rw [← Finset.prod_mul_distrib, Real.sqrt_prod]
  exact fun i _ => mul_nonneg (hP.1 _) (hQ.1 _)

private lemma hell_sq {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : IsDist P) (hQ : IsDist Q) : hell P Q ^ 2 = 2 - 2 * bhatt P Q := by
  unfold hell bhatt
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  calc
    _ = ∑ x, (P x + Q x - 2 * Real.sqrt (P x * Q x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sub_sq, Real.sq_sqrt (hP.1 x), Real.sq_sqrt (hQ.1 x), Real.sqrt_mul (hP.1 x)]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2, hQ.2]
      norm_num

private lemma posterior_pair_bound {κ : Type} [Fintype κ] (b : κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) {k l : κ} (hkl : k ≠ l) :
    b k / (∑ j, b j) * b l ≤ Real.sqrt (b k * b l) / 2 := by
  classical
  have hsum : b k + b l ≤ ∑ j, b j := by
    calc
      b k + b l = ∑ j ∈ ({k, l} : Finset κ), b j := by simp [hkl]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hb j)
  have hm : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  have hr := Real.sq_sqrt (mul_nonneg (hb k) (hb l))
  have hn := Real.sqrt_nonneg (b k * b l)
  rcases hm.eq_or_lt with hm | hm
  · rw [← hm, div_zero, zero_mul]
    positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    have ham : 2 * Real.sqrt (b k * b l) ≤ b k + b l := by
      rw [Real.sqrt_mul (hb k)]
      nlinarith [sq_nonneg (Real.sqrt (b k) - Real.sqrt (b l)),
        Real.sq_sqrt (hb k), Real.sq_sqrt (hb l)]
    nlinarith [mul_le_mul_of_nonneg_left (ham.trans hsum) hn]

private lemma weighted_difference {ι : Type} [Fintype ι] (d a : ι → ℝ)
    (hd : ∑ i, d i = 0) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i, d i * a i) ≤ (1 / 2) * ∑ i, |d i| := by
  calc
    _ ≤ ∑ i, (d i + |d i|) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : 0 ≤ d i
      · rw [abs_of_nonneg h]
        nlinarith [mul_le_mul_of_nonneg_left (ha i).2 h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (ha i).1]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hd, zero_add]; ring

theorem solution {κ Ω : Type} [Fintype κ] [Fintype Ω] (M : ℕ) (hM : Fintype.card κ ≤ M)
    (π : κ → ℝ) (hπ : IsDist π) (Q : κ → Ω → ℝ) (hQ : ∀ k, IsDist (Q k)) (s : ℕ) (_hs : 1 ≤ s)
    (Post : (Fin s → Ω) → κ → ℝ) (hPost : IsKernel Post) (τ : ℝ)
    (hτ : PostErrLE (fun p : κ × (Fin s → Ω) => π p.1 * prodDist (Q p.1) s p.2) Post τ) :
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      ∑ k, ∑ y : Fin s → Ω, ∑ k', π k * prodDist (Q k) s y * Post y k' *
          (if hell (Q k) (Q k') ^ 2 > γ then 1 else 0)
        ≤ (M / 2 : ℝ) * Real.exp (-(s * γ / 2)) + τ) ∧
    tv (fun k' => ∑ k, ∑ y : Fin s → Ω, π k * prodDist (Q k) s y * Post y k') π ≤ τ := by
  classical
  let Y := Fin s → Ω
  let b (y : Y) (k : κ) := π k * prodDist (Q k) s y
  let m (y : Y) := ∑ k, b y k
  let w (y : Y) (k : κ) := b y k / m y
  let d (y : Y) (l : κ) := m y * Post y l - b y l
  have hb (y : Y) (k : κ) : 0 ≤ b y k :=
    mul_nonneg (hπ.1 _) (Finset.prod_nonneg fun i _ => (hQ k).1 (y i))
  have hby (k : κ) : ∑ y, b y k = π k := by
    change (∑ y : Fin s → Ω, π k * prodDist (Q k) s y) = π k
    rw [← Finset.mul_sum, prodDist_sum, (hQ k).2, one_pow, mul_one]
  have hm (y : Y) : 0 ≤ m y := Finset.sum_nonneg fun k _ => hb y k
  have hw (y : Y) (k : κ) : 0 ≤ w y k := div_nonneg (hb y k) (hm y)
  have hwm (y : Y) (k : κ) : w y k * m y = b y k := by
    by_cases hy : m y = 0
    · have hk := Finset.single_le_sum (f := b y) (fun j _ => hb y j) (Finset.mem_univ k)
      change b y k ≤ m y at hk
      rw [hy, mul_zero]
      linarith [hb y k]
    · exact div_mul_cancel₀ _ hy
  have hws (y : Y) : ∑ k, w y k ≤ 1 := by
    change ∑ k, b y k / m y ≤ 1
    rw [← Finset.sum_div]
    change m y / m y ≤ 1
    exact div_self_le_one _
  have hds (y : Y) : ∑ l, d y l = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, (hPost y).2, mul_one, m, sub_self]
  have htv : (1 / 2) * (∑ y, ∑ l, |d y l|) ≤ τ := by
    simpa only [PostErrLE, tv, Fintype.sum_prod_type, d, m, b] using hτ
  constructor
  · intro γ hγ _
    let bad (k l : κ) : ℝ := if hell (Q k) (Q l) ^ 2 > γ then 1 else 0
    let a (y : Y) (l : κ) := ∑ k, w y k * bad k l
    have ha (y : Y) (l : κ) : 0 ≤ a y l ∧ a y l ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun k _ => mul_nonneg (hw y k) (by unfold bad; split <;> norm_num)
      · refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hws y)
        unfold bad
        split <;> simp [hw y k]
    have htransfer : (∑ y, ∑ l, d y l * a y l) ≤ τ := by
      refine le_trans (Finset.sum_le_sum fun y _ => weighted_difference (d y) (a y) (hds y) (ha y)) ?_
      rwa [← Finset.mul_sum]
    have hactual (y : Y) (l : κ) :
        (∑ k, b y k * Post y l * bad k l) = b y l * a y l + d y l * a y l := by
      rw [← add_mul]
      have hd : b y l + d y l = m y * Post y l := by dsimp [d]; ring
      rw [hd]
      simp only [a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = (w y k * m y) * Post y l * bad k l := by rw [hwm]
        _ = _ := by ring
    have hexact (y : Y) (l : κ) :
        b y l * a y l = ∑ k, w y k * b y l * bad k l := by
      simp only [a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    let E := Real.exp (-(s * γ / 2))
    have hpair (k l : κ) :
        (∑ y, w y k * b y l * bad k l) ≤ (E / 2) * (Real.sqrt (π k) * Real.sqrt (π l)) := by
      by_cases hk : hell (Q k) (Q l) ^ 2 > γ
      · have hkl : k ≠ l := by
          intro h
          subst l
          simp [hell] at hk
          linarith
        have haff : 0 ≤ bhatt (Q k) (Q l) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have hpow : bhatt (Q k) (Q l) ^ s ≤ E := by
          rw [hell_sq _ _ (hQ k) (hQ l)] at hk
          have he : bhatt (Q k) (Q l) ≤ Real.exp (-(γ / 2)) := by
            refine le_trans ?_ (Real.add_one_le_exp _)
            linarith
          calc
            _ ≤ Real.exp (-(γ / 2)) ^ s := pow_le_pow_left₀ haff he _
            _ = E := by rw [← Real.exp_nat_mul]; dsimp [E]; congr 1; ring
        have hroot (y : Y) : Real.sqrt (b y k * b y l) =
            (Real.sqrt (π k) * Real.sqrt (π l)) *
              prodDist (fun x => Real.sqrt (Q k x * Q l x)) s y := by
          change Real.sqrt ((π k * prodDist (Q k) s y) * (π l * prodDist (Q l) s y)) = _
          rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (hπ.1 k) (hπ.1 l)),
            Real.sqrt_mul (hπ.1 k), transcript_affinity _ _ (hQ k) (hQ l)]
        calc
          _ ≤ ∑ y, Real.sqrt (b y k * b y l) / 2 := by
            apply Finset.sum_le_sum
            intro y _
            simpa only [bad, if_pos hk, mul_one] using posterior_pair_bound (b y) (hb y) hkl
          _ = (bhatt (Q k) (Q l) ^ s / 2) * (Real.sqrt (π k) * Real.sqrt (π l)) := by
            simp only [hroot, ← Finset.sum_div, ← Finset.mul_sum]
            change (Real.sqrt (π k) * Real.sqrt (π l) *
              (∑ y : Fin s → Ω, prodDist (fun x => Real.sqrt (Q k x * Q l x)) s y)) / 2 = _
            rw [prodDist_sum, bhatt]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · simp only [bad, if_neg hk, mul_zero, Finset.sum_const_zero]
        dsimp [E]
        positivity
    have hcard : (∑ k, Real.sqrt (π k)) ^ 2 ≤ (M : ℝ) := by
      have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ => (1 : ℝ))
        (fun k => Real.sqrt (π k))
      rw [show (∑ k, Real.sqrt (π k) ^ 2) = 1 by simp [Real.sq_sqrt, hπ.1, hπ.2]] at hc
      have hc' : (∑ k, Real.sqrt (π k)) ^ 2 ≤ (Fintype.card κ : ℝ) := by simpa using hc
      exact hc'.trans (by exact_mod_cast hM)
    have hevent : (∑ y, ∑ l, b y l * a y l) ≤ (M / 2 : ℝ) * E := by
      simp_rw [hexact]
      rw [Finset.sum_comm (f := fun y l => ∑ k, w y k * b y l * bad k l)]
      simp_rw [Finset.sum_comm (f := fun y k => w y k * b y _ * bad k _)]
      calc
        _ ≤ ∑ l, ∑ k, (E / 2) * (Real.sqrt (π k) * Real.sqrt (π l)) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => hpair k l
        _ = (E / 2) * (∑ k, Real.sqrt (π k)) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hcard (by dsimp [E]; positivity : 0 ≤ E / 2)
          linarith
    change (∑ k, ∑ y : Y, ∑ l, b y k * Post y l * bad k l) ≤ (M / 2 : ℝ) * E + τ
    rw [Finset.sum_comm (f := fun k y => ∑ l, b y k * Post y l * bad k l)]
    simp_rw [Finset.sum_comm (f := fun k l => b _ k * Post _ l * bad k l), hactual,
      Finset.sum_add_distrib]
    exact add_le_add hevent htransfer
  · have hmarg (l : κ) : (∑ k, ∑ y : Y, b y k * Post y l) - π l = ∑ y, d y l := by
      rw [Finset.sum_comm, ← hby l, ← Finset.sum_sub_distrib]
      simp only [d, m, Finset.sum_mul]
    change (1 / 2) * (∑ l, |(∑ k, ∑ y : Y, b y k * Post y l) - π l|) ≤ τ
    simp_rw [hmarg]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rwa [Finset.sum_comm]
