-- Prove2me | solution 1 for SignFreeOracle.Separation.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:49:06.461448+00:00
-- url     : https://prove2.me/submissions/19433653-05ab-4225-b726-f92ebe823c0e

import Theorems.hex_de.hex_25.Thm_SignFreeOracle_Separation_corollary_5_2
import Theorems.hex_9f.hex_fe.Thm_SignFreeOracle_Separation_theorem_4_4

set_option autoImplicit false

open Filter Topology

namespace LBG

lemma eventually_poly_le_two_pow_sqrt (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ k ≤ 2 ^ (Nat.sqrt n) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (r := 2) (by norm_num)
  set K : ℝ := 2 ^ (2 * k) * (|C| + 1)
  have h3 : Tendsto (fun s : ℕ => ((s : ℝ)) ^ (2 * k) / 2 ^ s * K) atTop (𝓝 0) := by
    simpa using h1.mul_const K
  have h2 : ∀ᶠ s : ℕ in atTop, (|C| + 1) * ((s : ℝ) + 1) ^ (2 * k) ≤ 2 ^ s := by
    filter_upwards [h3.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with s hs hs1
    have : ((s : ℝ) + 1) ^ (2 * k) ≤ 2 ^ (2 * k) * (s : ℝ) ^ (2 * k) := by
      rw [← mul_pow]; gcongr; have : (1:ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    have hp : (0:ℝ) < 2 ^ s := by positivity
    have hC : (0:ℝ) < |C| + 1 := by positivity
    have e : (s : ℝ) ^ (2 * k) / 2 ^ s * K = (|C| + 1) * (2 ^ (2 * k) * (s : ℝ) ^ (2 * k)) / 2 ^ s := by
      simp only [K]; ring
    rw [e, div_lt_one hp] at hs
    nlinarith [mul_le_mul_of_nonneg_left this hC.le]
  have hsq : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b * b, fun a ha => ?_⟩
    exact Nat.le_sqrt.2 ha
  filter_upwards [hsq.eventually h2] with n hn
  have hle : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    have : (n:ℝ) + 1 ≤ ((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) := by exact_mod_cast this
    push_cast at this; nlinarith
  calc C * ((n : ℝ) + 1) ^ k ≤ (|C| + 1) * ((n : ℝ) + 1) ^ k := by
        gcongr; linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (((Nat.sqrt n : ℝ) + 1) ^ 2) ^ k := by gcongr
    _ = (|C| + 1) * ((Nat.sqrt n : ℝ) + 1) ^ (2 * k) := by rw [← pow_mul]
    _ ≤ _ := hn

lemma poly_eval_le (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  apply Nat.mul_le_mul_left
  calc x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ x) i
    _ ≤ (x + 1) ^ p.natDegree := Nat.pow_le_pow_right (Nat.succ_pos x) this

lemma logN_le (n : ℕ) : SignFreeOracle.Separation.logN n ≤ n := by
  unfold SignFreeOracle.Separation.logN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : (n:ℝ) < 2 ^ (n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hn)]
  exact this.le

lemma bits_le (n : ℕ) : SignFreeOracle.Separation.bits n ≤ 15 * n ^ 5 := by
  unfold SignFreeOracle.Separation.bits
  have h := logN_le n
  have h0 : 0 ≤ SignFreeOracle.Separation.logN n ∨ SignFreeOracle.Separation.logN n < 0 := le_or_gt _ _
  apply Nat.floor_le_of_le
  push_cast
  have hsq : SignFreeOracle.Separation.logN n ^ 2 ≤ (n:ℝ) ^ 2 := by
    rcases h0 with h0 | h0
    · exact pow_le_pow_left₀ h0 h 2
    · -- logN n < 0 only if n = 0 or 1... logb of 0<x<1; n is nat so n=0 gives 0
      unfold SignFreeOracle.Separation.logN at h0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h0
      · have : (1:ℝ) ≤ n := by exact_mod_cast hn
        have := Real.logb_nonneg (b := 2) (by norm_num) this
        linarith
  have : (n:ℝ) ^ 3 * SignFreeOracle.Separation.logN n ^ 2 ≤ (n:ℝ) ^ 3 * (n:ℝ) ^ 2 := by gcongr
  nlinarith

end LBG

namespace LBG
open SignFreeOracle.Separation QAlgorithms.Complexity

lemma exists_le_of_le_permMean {N : ℕ} (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ)
    (h : c ≤ permMean f) : ∃ π, c ≤ f π := by
  by_contra hc
  push Not at hc
  have hcard : (0:ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have : ∑ π, f π < ∑ _π : Equiv.Perm (Fin N), c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun π _ => hc π)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  unfold permMean at h
  rw [le_div_iff₀ hcard] at h
  linarith

lemma permMean_ge {N : ℕ} (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ) (h : ∀ π, c ≤ f π) :
    c ≤ permMean f := by
  have hcard : (0:ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  unfold permMean
  rw [le_div_iff₀ hcard]
  have : ∑ _π : Equiv.Perm (Fin N), c ≤ ∑ π, f π := Finset.sum_le_sum (fun π _ => h π)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma exists_of_le_pmf_sum {α : Type} [Fintype α] (D : PMF α) (h : α → ℝ) (c : ℝ)
    (hc : c ≤ ∑ a, (D a).toReal * h a) : ∃ a, D a ≠ 0 ∧ c ≤ h a := by
  by_contra hne
  push Not at hne
  have hsum : ∑ a, (D a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top D a)]
    have := D.tsum_coe
    rw [tsum_fintype] at this
    rw [this]; simp
  obtain ⟨a0, ha0⟩ : ∃ a, D a ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at hsum
  have hlt : ∑ a, (D a).toReal * h a < ∑ a, (D a).toReal * c := by
    apply Finset.sum_lt_sum
    · intro a _
      by_cases hDa : D a = 0
      · simp [hDa]
      · exact mul_le_mul_of_nonneg_left (hne a hDa).le ENNReal.toReal_nonneg
    · refine ⟨a0, Finset.mem_univ _, ?_⟩
      have hpos : 0 < (D a0).toReal :=
        ENNReal.toReal_pos ha0 (PMF.apply_ne_top D a0)
      exact mul_lt_mul_of_pos_left (hne a0 ha0) hpos
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  linarith

lemma exists_of_lt_extensionMean {N : ℕ} (σ : PartialLabel N) (f : Equiv.Perm (Fin N) → ℝ)
    (c : ℝ) (hc0 : 0 ≤ c) (h : c < extensionMean σ f) : ∃ π, Extends σ π ∧ c < f π := by
  classical
  by_contra hne
  push Not at hne
  unfold extensionMean at h
  set S := Finset.univ.filter (Extends σ)
  have hle : ∑ π ∈ S, f π ≤ ∑ _π ∈ S, c :=
    Finset.sum_le_sum (fun π hπ => hne π (Finset.mem_filter.1 hπ).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · have : (S.card : ℝ) = 0 := by exact_mod_cast h0
    simp only [this, div_zero] at h
    linarith
  · have hpos : (0:ℝ) < S.card := by exact_mod_cast h0
    rw [lt_div_iff₀ hpos] at h
    linarith

lemma two_rpow_neg_le (n : ℕ) (hn : 4 ≤ n) :
    (2:ℝ) ^ (-(n:ℝ) * logN n) ≤ 1 / 10 := by
  have hl : 1 ≤ logN n := by
    unfold logN
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    simpa using this
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hexp : -(n:ℝ) * logN n ≤ -4 := by nlinarith
  calc (2:ℝ) ^ (-(n:ℝ) * logN n) ≤ (2:ℝ) ^ (-4:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 1 / 16 := by
        rw [show (-4:ℝ) = -((4:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
    _ ≤ 1 / 10 := by norm_num

end LBG

open SignFreeOracle.Separation QAlgorithms.Complexity LBG

theorem solution (p q : Polynomial ℕ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n)) (Bits (p.eval (bits n))),
      A.budget (q.eval (bits n)) →
      (∃ π : Equiv.Perm (Fin (2 ^ bits n)), ∀ w,
        A.accept (anyGraphQuery (yesGraph n NB B) π) w < (2 / 3 : ℝ)) ∨
      (∃ (U : Set (Fin (2 ^ bits n))) (π : Equiv.Perm (Fin (2 ^ bits n)))
          (w : Bits (p.eval (bits n))), U.ncard ≤ 2 ^ Nat.sqrt n ∧
        (1 / 3 : ℝ) < A.accept (anyGraphQuery (noGraph n NB B U) π) w) := by
  obtain ⟨n1, hcor⟩ := corollary_5_2
  obtain ⟨n2, h44⟩ := theorem_4_4
  -- polynomial bounds
  set cP : ℕ := (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * 16 ^ p.natDegree
  set kP : ℕ := 5 * p.natDegree
  set cQ : ℕ := (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i) * 16 ^ q.natDegree
  set kQ : ℕ := 5 * q.natDegree
  have hbits1 : ∀ n, bits n + 1 ≤ 16 * (n + 1) ^ 5 := by
    intro n
    have := bits_le n
    have : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ n) 5
    have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    omega
  have hPle : ∀ n, p.eval (bits n) ≤ cP * (n + 1) ^ kP := by
    intro n
    refine (poly_eval_le p (bits n)).trans ?_
    simp only [cP, kP, mul_assoc]
    apply Nat.mul_le_mul_left
    calc (bits n + 1) ^ p.natDegree ≤ (16 * (n + 1) ^ 5) ^ p.natDegree :=
          Nat.pow_le_pow_left (hbits1 n) _
      _ = 16 ^ p.natDegree * (n + 1) ^ (5 * p.natDegree) := by rw [mul_pow, ← pow_mul]
  have hQle : ∀ n, q.eval (bits n) ≤ cQ * (n + 1) ^ kQ := by
    intro n
    refine (poly_eval_le q (bits n)).trans ?_
    simp only [cQ, kQ, mul_assoc]
    apply Nat.mul_le_mul_left
    calc (bits n + 1) ^ q.natDegree ≤ (16 * (n + 1) ^ 5) ^ q.natDegree :=
          Nat.pow_le_pow_left (hbits1 n) _
      _ = 16 ^ q.natDegree * (n + 1) ^ (5 * q.natDegree) := by rw [mul_pow, ← pow_mul]
  obtain ⟨n3, hn3⟩ := eventually_atTop.1
    ((eventually_poly_le_two_pow_sqrt kQ ((cQ : ℝ) + 1)).and
      (eventually_poly_le_two_pow_sqrt (kP + kQ + 2) (40 * ((cP : ℝ) + 1) * ((cQ : ℝ) + 1))))
  refine ⟨max (max n1 n2) (max n3 4), ?_⟩
  intro n hn hadm NB B hB
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : n2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3' : n3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨hQpow, hεpow⟩ := hn3 n hn3'
  set P := p.eval (bits n)
  set Q := q.eval (bits n)
  have hnr : (1:ℝ) ≤ (n:ℝ) + 1 := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  -- Q < 2^√n
  have hQlt : Q < 2 ^ Nat.sqrt n := by
    have h1 : (Q : ℝ) ≤ (cQ : ℝ) * ((n:ℝ) + 1) ^ kQ := by exact_mod_cast hQle n
    have h2 : (1:ℝ) ≤ ((n:ℝ) + 1) ^ kQ := one_le_pow₀ hnr
    have : (Q : ℝ) < 2 ^ Nat.sqrt n := by nlinarith
    exact_mod_cast this
  -- error bound
  set t : ℕ := 2 ^ Nat.sqrt n
  set γ : ℝ := ((2:ℝ) ^ n)⁻¹
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hlogγ : Real.logb 2 (1 / γ) = n := by
    simp only [γ, one_div, inv_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]
  set ε : ℝ := 2 * ((P : ℝ) + Real.logb 2 (1 / γ)) * (2 * n * Q) / t + γ
  have hε : ε + (2:ℝ) ^ (-(n:ℝ) * logN n) < 1 / 3 := by
    have hrp := two_rpow_neg_le n hn4
    have hγs : γ ≤ 1 / 10 := by
      simp only [γ]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : (16:ℝ) ≤ 2 ^ n := by
        calc (16:ℝ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn4
      linarith
    have htpos : (0:ℝ) < t := by positivity
    have hP : (P : ℝ) ≤ (cP : ℝ) * ((n:ℝ) + 1) ^ kP := by exact_mod_cast hPle n
    have hQ : (Q : ℝ) ≤ (cQ : ℝ) * ((n:ℝ) + 1) ^ kQ := by exact_mod_cast hQle n
    have h1 : ((n:ℝ) + 1) ^ (kP + kQ + 2) = ((n:ℝ) + 1) ^ kP * ((n:ℝ) + 1) ^ kQ * ((n:ℝ) + 1) ^ 2 := by
      rw [pow_add, pow_add]
    have hA1 : (1:ℝ) ≤ ((n:ℝ) + 1) ^ kP := one_le_pow₀ hnr
    have hA2 : (1:ℝ) ≤ ((n:ℝ) + 1) ^ kQ := one_le_pow₀ hnr
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hPn : (P : ℝ) + n ≤ ((cP:ℝ) + 1) * ((n:ℝ) + 1) ^ kP * ((n:ℝ) + 1) := by
      have : (n:ℝ) ≤ ((n:ℝ) + 1) ^ kP * ((n:ℝ) + 1) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) cP]
    have hnQ : (n:ℝ) * Q ≤ ((cQ:ℝ) + 1) * ((n:ℝ) + 1) ^ kQ * ((n:ℝ) + 1) := by
      have : (Q:ℝ) ≤ ((cQ:ℝ) + 1) * ((n:ℝ) + 1) ^ kQ := by nlinarith
      have hQ0 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
      nlinarith
    have hmain : 2 * ((P : ℝ) + n) * (2 * n * Q) ≤ (t : ℝ) / 10 := by
      have hprod : ((P : ℝ) + n) * ((n:ℝ) * Q) ≤
          (((cP:ℝ) + 1) * ((n:ℝ) + 1) ^ kP * ((n:ℝ) + 1)) *
            (((cQ:ℝ) + 1) * ((n:ℝ) + 1) ^ kQ * ((n:ℝ) + 1)) :=
        mul_le_mul hPn hnQ (by positivity) (by positivity)
      have ht' : (t:ℝ) = 2 ^ Nat.sqrt n := by simp [t]
      rw [ht']
      have e1 : (((cP:ℝ) + 1) * ((n:ℝ) + 1) ^ kP * ((n:ℝ) + 1)) *
            (((cQ:ℝ) + 1) * ((n:ℝ) + 1) ^ kQ * ((n:ℝ) + 1)) =
          ((cP:ℝ) + 1) * ((cQ:ℝ) + 1) * ((n:ℝ) + 1) ^ (kP + kQ + 2) := by rw [h1]; ring
      have e2 : 2 * ((P : ℝ) + n) * (2 * n * Q) = 4 * (((P : ℝ) + n) * ((n:ℝ) * Q)) := by ring
      rw [e2]
      linarith
    have hfirst : 2 * ((P : ℝ) + Real.logb 2 (1 / γ)) * (2 * n * Q) / t ≤ 1 / 10 := by
      rw [hlogγ, div_le_iff₀ htpos]; linarith
    simp only [ε]
    linarith
  -- main argument
  intro A hA
  rw [or_iff_not_imp_left]
  intro hyes
  push Not at hyes
  choose w hw using hyes
  obtain ⟨D, hD, hbound⟩ := hcor n hn1 hadm NB B hB P t w γ ht hγ hγ1
  have hb := hbound ∅ (yesGraph n NB B) (Or.inl rfl) Q A hA
  have hpm : (2 / 3 : ℝ) ≤ permMean (fun π => A.accept (anyGraphQuery (yesGraph n NB B) π) (w π)) :=
    permMean_ge _ _ hw
  have hres : (2 / 3 : ℝ) - ε ≤ resampledMean w D
      (fun π input => A.accept (anyGraphQuery (yesGraph n NB B) π) input) := by
    have := (abs_le.1 hb).2
    linarith
  unfold resampledMean at hres
  obtain ⟨π0, hπ0⟩ := exists_le_of_le_permMean _ _ hres
  obtain ⟨σ, hDσ, hσ⟩ := exists_of_le_pmf_sum (D (w π0)) _ _ hπ0
  classical
  set U : Set (Fin (2 ^ bits n)) :=
    ↑(Finset.univ.filter fun v => (σ.val v).isSome = true) with hUdef
  have hUcard : U.ncard ≤ 2 ^ Nat.sqrt n := by
    rw [hUdef, Set.ncard_coe_finset]
    have := hD.1 (w π0) σ hDσ
    unfold PartialLabel.size at this
    convert this using 2
  have hσU : ∀ v, (σ.val v).isSome ↔ v ∈ U := by
    intro v; simp [hUdef]
  let A' : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n)) (Finset (Fin (2 ^ bits n))) :=
    ⟨A.coins, fun _ r => A.tree (w π0) r⟩
  have hA' : A'.budget Q := fun _ r O => hA _ r O
  have h4 := h44 n hn2 hadm NB B hB U σ hUcard hσU Q A' hQlt hA'
  have hacc : ∀ (G : SimpleGraph (Fin (2 ^ bits n))) (π : Equiv.Perm (Fin (2 ^ bits n))),
      A'.accept (anyGraphQuery G π) (fixedSeed σ) = A.accept (anyGraphQuery G π) (w π0) := by
    intro G π; rfl
  simp only [hacc] at h4
  have hno : (1 / 3 : ℝ) < extensionMean σ
      (fun π => A.accept (anyGraphQuery (noGraph n NB B U) π) (w π0)) := by
    have := (abs_le.1 h4).2
    simp only at hσ
    linarith
  obtain ⟨π', -, hπ'⟩ := exists_of_lt_extensionMean σ _ _ (by norm_num) hno
  exact ⟨U, π', w π0, hUcard, hπ'⟩
