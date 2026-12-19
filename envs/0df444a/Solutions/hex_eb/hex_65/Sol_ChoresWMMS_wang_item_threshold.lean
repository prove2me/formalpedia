-- Prove2me | solution 1 for ChoresWMMS.wang_item_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:04:45.570193+00:00
-- url     : https://prove2.me/submissions/d82c6cc2-1fca-46dc-ba7f-c0816c607ec1

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

namespace WTH

theorem core {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hV : I.Valid)
    (i : Fin n) (hA : Antitone (I.v i)) (e : Fin m)
    (he : ∑ j ∈ univ.filter (fun j => I.w i < I.w j), ⌊I.w j / I.w i⌋₊ < e.val + 1) :
    I.v i e ≤ WMMS I i := by
  have hwi := hV.1 i
  -- a WMMS-defining partition
  obtain ⟨A, _, hA0⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I i A)
  have hWM : WMMS I i = I.w i * unfairness I i A := by unfold WMMS; rw [hA0]
  set μ := unfairness I i A with hμ
  have hbund : ∀ j, I.cost i (bundle A j) ≤ I.w j * μ := by
    intro j
    have : I.cost i (bundle A j) / I.w j ≤ μ := by
      rw [hμ]; unfold unfairness
      exact Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
    rwa [div_le_iff₀ (hV.1 j), mul_comm] at this
  by_contra hcon
  rw [not_le, hWM] at hcon
  -- every item up to e costs more than w_i μ
  set P := univ.filter (fun x : Fin m => x ≤ e) with hP
  have hcardP : P.card = e.val + 1 := by
    rw [hP]
    have : univ.filter (fun x : Fin m => x ≤ e) = Finset.Iic e := by ext; simp
    rw [this, Fin.card_Iic]
  have hcostP : ∀ x ∈ P, I.w i * μ < I.v i x := by
    intro x hx
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact lt_of_lt_of_le hcon (hA hx)
  -- count per bundle
  set t : Fin n → ℕ := fun j => (P.filter fun x => A x = j).card with ht
  have hsum : ∑ j, t j = e.val + 1 := by
    rw [← hcardP, ht]
    exact (Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (A x))).symm
  have htj : ∀ j, t j ≤ if I.w i < I.w j then ⌊I.w j / I.w i⌋₊ else 0 := by
    intro j
    rcases Nat.eq_zero_or_pos (t j) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · -- t_j * (w_i μ) < v_i(A_j) ≤ w_j μ
      have hlow : (t j : ℝ) * (I.w i * μ) < I.cost i (bundle A j) := by
        have hsub : P.filter (fun x => A x = j) ⊆ bundle A j := by
          intro x hx; simp only [Finset.mem_filter] at hx; unfold bundle; simp [hx.2]
        calc (t j : ℝ) * (I.w i * μ) = ∑ x ∈ P.filter (fun x => A x = j), I.w i * μ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ x ∈ P.filter (fun x => A x = j), I.v i x := by
              apply Finset.sum_lt_sum_of_nonempty
              · exact Finset.card_pos.mp hpos
              · intro x hx; exact hcostP x (Finset.mem_filter.mp hx).1
          _ ≤ I.cost i (bundle A j) := by
              unfold Instance.cost
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hV.2 i x
      have hup := hbund j
      have hc : 0 ≤ I.cost i (bundle A j) := Finset.sum_nonneg fun x _ => hV.2 i x
      have hμnn : 0 ≤ μ := by
        by_contra h
        rw [not_le] at h
        have := mul_neg_of_pos_of_neg (hV.1 j) h
        linarith
      have hμpos : 0 < μ := by
        rcases hμnn.lt_or_eq with h | h
        · exact h
        · rw [← h] at hlow hup
          simp only [mul_zero] at hlow hup
          linarith
      have hlt : (t j : ℝ) < I.w j / I.w i := by
        rw [lt_div_iff₀ hwi]
        nlinarith
      have h1 : (1 : ℝ) ≤ t j := by exact_mod_cast hpos
      have hgt : I.w i < I.w j := by
        have : 1 < I.w j / I.w i := lt_of_le_of_lt h1 hlt
        rwa [one_lt_div hwi] at this
      rw [if_pos hgt]
      exact Nat.le_floor hlt.le
  have : ∑ j, t j ≤ ∑ j ∈ univ.filter (fun j => I.w i < I.w j), ⌊I.w j / I.w i⌋₊ := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun j _ => htj j
  omega

end WTH

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hV : I.Valid) :
    (∀ (i : Fin n), Antitone (I.v i) → ∀ e : Fin m,
      ∑ j ∈ univ.filter (fun j => I.w i < I.w j), ⌊I.w j / I.w i⌋₊ < e.val + 1 →
      I.v i e ≤ WMMS I i) ∧
    (Antitone I.w → ∀ (k : Fin n) (hk : k.val + 1 < n), Antitone (I.v k) →
      Antitone (I.v ⟨k.val + 1, hk⟩) → ∀ e : Fin m,
      ∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ k.val),
          ⌊I.w j / I.w ⟨k.val + 1, hk⟩⌋₊ < e.val + 1 →
      I.v k e ≤ WMMS I k ∧ I.v ⟨k.val + 1, hk⟩ e ≤ WMMS I ⟨k.val + 1, hk⟩) := by
  refine ⟨fun i hA e he => WTH.core I hV i hA e he, ?_⟩
  intro hw k hk hAk hAk1 e he
  set k1 : Fin n := ⟨k.val + 1, hk⟩ with hk1
  have hsub : ∀ i : Fin n, i.val ≤ k.val + 1 →
      univ.filter (fun j => I.w i < I.w j) ⊆ univ.filter (fun j : Fin n => j.val ≤ k.val) := by
    intro i hki j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hcon
    rw [not_le] at hcon
    have : I.w j ≤ I.w i := hw (show i ≤ j by rw [Fin.le_def]; omega)
    linarith
  have hkk1 : I.w k1 ≤ I.w k := hw (show k ≤ k1 by rw [Fin.le_def, hk1]; simp)
  constructor
  · apply WTH.core I hV k hAk e
    calc ∑ j ∈ univ.filter (fun j => I.w k < I.w j), ⌊I.w j / I.w k⌋₊
        ≤ ∑ j ∈ univ.filter (fun j => I.w k < I.w j), ⌊I.w j / I.w k1⌋₊ := by
          apply Finset.sum_le_sum
          intro j _
          apply Nat.floor_le_floor
          exact div_le_div_of_nonneg_left (hV.1 j).le (hV.1 k1) hkk1
      _ ≤ ∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ k.val), ⌊I.w j / I.w k1⌋₊ :=
          Finset.sum_le_sum_of_subset (hsub k (by omega))
      _ < e.val + 1 := he
  · apply WTH.core I hV k1 hAk1 e
    calc ∑ j ∈ univ.filter (fun j => I.w k1 < I.w j), ⌊I.w j / I.w k1⌋₊
        ≤ ∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ k.val), ⌊I.w j / I.w k1⌋₊ :=
          Finset.sum_le_sum_of_subset (hsub k1 (by rw [hk1]))
      _ < e.val + 1 := he
