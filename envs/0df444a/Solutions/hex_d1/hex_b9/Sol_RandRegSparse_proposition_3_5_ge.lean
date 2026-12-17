-- Prove2me | solution 1 for RandRegSparse.proposition_3_5_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:25:14.530016+00:00
-- url     : https://prove2.me/submissions/ebd3df4a-edd2-4232-9bdb-ba7c7f3ab8f8

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig
import Theorems.hex_d4.hex_42.Thm_RandRegSparse_fulfilled_min_cut


namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38


namespace RandRegSparse.PermCount

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `descFactorial` ratio: `b^{\underline k} N^k ≤ N^{\underline k} b^k` for `b ≤ N`. -/
lemma descFactorial_mul_pow_le {b N : ℕ} (hbN : b ≤ N) (k : ℕ) :
    b.descFactorial k * N ^ k ≤ N.descFactorial k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    by_cases hk : b ≤ k
    · simp [Nat.sub_eq_zero_of_le hk]
    · push_neg at hk
      have h1 : (b - k) * N ≤ (N - k) * b := by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + k := ⟨b - k, by omega⟩
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + k := ⟨N - k, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      calc (b - k) * b.descFactorial k * (N ^ k * N)
          = ((b - k) * N) * (b.descFactorial k * N ^ k) := by ring
        _ ≤ ((N - k) * b) * (N.descFactorial k * b ^ k) := Nat.mul_le_mul h1 ih
        _ = (N - k) * N.descFactorial k * (b ^ k * b) := by ring

lemma choose_mul_pow_le {b N : ℕ} (hbN : b ≤ N) (k : ℕ) :
    b.choose k * N ^ k ≤ N.choose k * b ^ k := by
  have h := descFactorial_mul_pow_le hbN k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf := Nat.factorial_pos k
  have : k.factorial * (b.choose k * N ^ k) ≤ k.factorial * (N.choose k * b ^ k) := by
    calc k.factorial * (b.choose k * N ^ k) = k.factorial * b.choose k * N ^ k := by ring
      _ ≤ k.factorial * N.choose k * b ^ k := h
      _ = k.factorial * (N.choose k * b ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left this hf

/-- Number of permutations mapping `A` into `B`. -/
def cnt (A B : Finset α) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm α => A.map σ.toEmbedding ⊆ B)).card

lemma exists_perm_image {A A' : Finset α} (h : A.card = A'.card) :
    ∃ τ : Equiv.Perm α, A'.map τ.toEmbedding = A := by
  have e1 : {x // x ∈ A'} ≃ {x // x ∈ A} :=
    (Fintype.equivOfCardEq (by simp [h]))
  have e2 : {x // ¬ x ∈ A'} ≃ {x // ¬ x ∈ A} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp [h])
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : Equiv.subtypeCongr e1 e2 x = (e1 ⟨x, hx⟩ : α) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [this]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩ : α), (e1.symm ⟨y, hy⟩).2, ?_⟩
    have : Equiv.subtypeCongr e1 e2 (e1.symm ⟨y, hy⟩ : α) = (e1 (e1.symm ⟨y, hy⟩) : α) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
    rw [this]
    simp

lemma cnt_eq_of_card_eq {A A' : Finset α} (B : Finset α) (h : A.card = A'.card) :
    cnt A B = cnt A' B := by
  obtain ⟨τ, hτ⟩ := exists_perm_image h
  unfold cnt
  refine Finset.card_bij (fun σ _ => σ * τ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply hσ
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
    refine ⟨τ x, ?_, rfl⟩
    rw [← hτ]
    exact Finset.mem_map_of_mem _ hx
  · intro σ₁ _ σ₂ _ h
    simpa using h
  · intro σ hσ
    refine ⟨σ * τ⁻¹, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply hσ
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨τ⁻¹ x, ?_, by simp⟩
    rw [← hτ] at hx
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz

/-- Double counting: `cnt A B · C(N, |A|) = N! · C(|B|, |A|)`. -/
lemma cnt_mul_choose (A B : Finset α) :
    cnt A B * (Fintype.card α).choose A.card =
      (Fintype.card α).factorial * B.card.choose A.card := by
  set k := A.card
  have hsum : ∑ A' ∈ powersetCard k (univ : Finset α), cnt A' B =
      cnt A B * (Fintype.card α).choose k := by
    rw [Finset.sum_congr rfl (g := fun _ => cnt A B), sum_const, card_powersetCard, card_univ,
      smul_eq_mul, mul_comm]
    intro A' hA'
    rw [mem_powersetCard] at hA'
    exact cnt_eq_of_card_eq B (by rw [hA'.2])
  rw [← hsum]
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm α, (∑ A' ∈ powersetCard k (univ : Finset α),
      if A'.map σ.toEmbedding ⊆ B then 1 else 0) = B.card.choose k := by
    intro σ
    rw [← Finset.card_filter]
    have : (powersetCard k (univ : Finset α)).filter (fun A' => A'.map σ.toEmbedding ⊆ B) =
        powersetCard k (B.map σ.symm.toEmbedding) := by
      ext A'
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hc, hs⟩
        refine ⟨?_, hc⟩
        intro x hx
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨σ x, hs (Finset.mem_map_of_mem _ hx), by simp⟩
      · rintro ⟨hs, hc⟩
        refine ⟨hc, ?_⟩
        intro y hy
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have := hs hx
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at this
        obtain ⟨z, hz, hzx⟩ := this
        rw [← hzx]; simpa using hz
    rw [this, card_powersetCard, card_map]
  rw [Finset.sum_congr rfl (fun σ _ => hσ σ), sum_const, card_univ, Fintype.card_perm,
    smul_eq_mul]

lemma cnt_le (A B : Finset α) :
    (cnt A B : ℝ) ≤ (Fintype.card α).factorial *
      ((B.card : ℝ) / Fintype.card α) ^ A.card := by
  set N := Fintype.card α
  set k := A.card
  have hkN : k ≤ N := by simpa [N] using Finset.card_le_univ A
  have hbN : B.card ≤ N := by simpa [N] using Finset.card_le_univ B
  have h1 := cnt_mul_choose A B
  have h2 := choose_mul_pow_le hbN k
  have hC : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
  by_cases hN : N = 0
  · have hk0 : k = 0 := by omega
    have hcnt : cnt A B ≤ (Fintype.card (Equiv.Perm α)) := by
      unfold cnt; exact (Finset.card_le_univ _)
    rw [Fintype.card_perm] at hcnt
    rw [hk0, pow_zero, mul_one]; exact_mod_cast hcnt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1' : (cnt A B : ℝ) * N.choose k = N.factorial * (B.card.choose k) := by exact_mod_cast h1
  have h2' : ((B.card.choose k : ℕ) : ℝ) * (N : ℝ) ^ k ≤ (N.choose k : ℝ) * (B.card : ℝ) ^ k := by
    exact_mod_cast h2
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have hfac : (0 : ℝ) ≤ N.factorial := by positivity
  have : (cnt A B : ℝ) * N.choose k * (N : ℝ) ^ k ≤ N.factorial * (B.card : ℝ) ^ k * N.choose k := by
    rw [h1']
    calc (N.factorial : ℝ) * (B.card.choose k : ℕ) * (N : ℝ) ^ k
        = N.factorial * ((B.card.choose k : ℕ) * (N : ℝ) ^ k) := by ring
      _ ≤ N.factorial * ((N.choose k : ℝ) * (B.card : ℝ) ^ k) := mul_le_mul_of_nonneg_left h2' hfac
      _ = N.factorial * (B.card : ℝ) ^ k * N.choose k := by ring
  nlinarith

/-- Union bound: the number of permutations sending at least `k` points of `A` into `B` is at most
`C(|A|, k) · N! · (|B|/N)^k`. -/
lemma card_filter_le (A B : Finset α) (k : ℕ) :
    ((univ.filter (fun σ : Equiv.Perm α => k ≤ (A.filter (fun x => σ x ∈ B)).card)).card : ℝ) ≤
      (A.card.choose k : ℝ) * ((Fintype.card α).factorial *
        ((B.card : ℝ) / Fintype.card α) ^ k) := by
  have hsub : univ.filter (fun σ : Equiv.Perm α => k ≤ (A.filter (fun x => σ x ∈ B)).card) ⊆
      (powersetCard k A).biUnion
        (fun A' => univ.filter (fun σ : Equiv.Perm α => A'.map σ.toEmbedding ⊆ B)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hσ
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨A', ⟨fun x hx => (mem_filter.1 (hA'sub hx)).1, hA'card⟩, ?_⟩
    intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (mem_filter.1 (hA'sub hx)).2
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h' : ((univ.filter (fun σ : Equiv.Perm α => k ≤ (A.filter (fun x => σ x ∈ B)).card)).card : ℝ)
      ≤ ∑ A' ∈ powersetCard k A, (cnt A' B : ℝ) := by
    unfold cnt; exact_mod_cast h
  refine h'.trans ?_
  calc ∑ A' ∈ powersetCard k A, (cnt A' B : ℝ)
      ≤ ∑ A' ∈ powersetCard k A, ((Fintype.card α).factorial *
          ((B.card : ℝ) / Fintype.card α) ^ k) := by
        apply Finset.sum_le_sum
        intro A' hA'
        have := cnt_le A' B
        rwa [(mem_powersetCard.1 hA').2] at this
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

end RandRegSparse.PermCount


namespace RandRegSparse.P35

open Finset

variable {n d : ℕ}

lemma card_biconfig : Fintype.card (BiConfig n d) = (n * d).factorial := by
  simp [BiConfig, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]

lemma bcmProb_eq (A : BiConfig n d → Prop) [DecidablePred A] :
    bcmProb A = ((univ.filter A).card : ℝ) / (n * d).factorial := by
  unfold bcmProb
  rw [card_biconfig]
  congr 3
  ext σ
  simp

lemma bcmProb_nonneg (A : BiConfig n d → Prop) : 0 ≤ bcmProb A := by
  unfold bcmProb; positivity

lemma bcmProb_mono {A B : BiConfig n d → Prop} (h : ∀ σ, A σ → B σ) : bcmProb A ≤ bcmProb B := by
  classical
  rw [bcmProb_eq, bcmProb_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun σ hσ => by
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢; exact h σ hσ)

lemma bcmProb_or_le (A B : BiConfig n d → Prop) :
    bcmProb (fun σ => A σ ∨ B σ) ≤ bcmProb A + bcmProb B := by
  classical
  rw [bcmProb_eq, bcmProb_eq, bcmProb_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : univ.filter (fun σ : BiConfig n d => A σ ∨ B σ) = univ.filter A ∪ univ.filter B := by
    ext σ; simp
  rw [this]
  exact_mod_cast Finset.card_union_le _ _

lemma bcmProb_exists_le {ι : Type*} (s : Finset ι) (A : ι → BiConfig n d → Prop) :
    bcmProb (fun σ => ∃ i ∈ s, A i σ) ≤ ∑ i ∈ s, bcmProb (A i) := by
  classical
  rw [bcmProb_eq]
  simp_rw [bcmProb_eq (A _)]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : univ.filter (fun σ : BiConfig n d => ∃ i ∈ s, A i σ) ⊆
      s.biUnion (fun i => univ.filter (A i)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨i, hi, h⟩ := hσ
    exact mem_biUnion.2 ⟨i, hi, by simpa using h⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Generic configuration-model bound. -/
lemma bcmProb_count_le (A B : Finset (Fin n × Fin d)) (k : ℕ) :
    bcmProb (fun σ : BiConfig n d => k ≤ (A.filter (fun x => σ x ∈ B)).card) ≤
      (A.card.choose k : ℝ) * ((B.card : ℝ) / (n * d)) ^ k := by
  classical
  rw [bcmProb_eq]
  have h := PermCount.card_filter_le A B k
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have hf : (0 : ℝ) < ((n * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf]
  have e : ((n * d : ℕ) : ℝ) = (n : ℝ) * d := by push_cast; ring
  rw [e] at h
  calc ((univ.filter (fun σ : BiConfig n d => k ≤ (A.filter (fun x => σ x ∈ B)).card)).card : ℝ)
      ≤ (A.card.choose k : ℝ) * (((n * d).factorial : ℕ) * ((B.card : ℝ) / (n * d)) ^ k) := by
        convert h using 3
    _ = _ := by ring

lemma bcmProb_count_inv_le (A B : Finset (Fin n × Fin d)) (k : ℕ) :
    bcmProb (fun σ : BiConfig n d => k ≤ (A.filter (fun x => σ.symm x ∈ B)).card) ≤
      (A.card.choose k : ℝ) * ((B.card : ℝ) / (n * d)) ^ k := by
  classical
  refine le_trans (le_of_eq ?_) (bcmProb_count_le A B k)
  rw [bcmProb_eq, bcmProb_eq]
  congr 2
  refine Finset.card_bij (fun σ _ => σ.symm) ?_ ?_ ?_
  · intro σ hσ; simpa using hσ
  · intro σ₁ _ σ₂ _ h; simpa using congrArg Equiv.symm h
  · intro σ hσ
    exact ⟨σ.symm, by simpa using hσ, by simp⟩

lemma edgeCount_eq (σ : BiConfig n d) (S T : Finset (Fin n)) :
    σ.edgeCount S T = ((S ×ˢ (univ : Finset (Fin d))).filter
      (fun x => σ x ∈ T ×ˢ (univ : Finset (Fin d)))).card := by
  unfold BiConfig.edgeCount
  congr 1
  ext x
  simp [Finset.mem_product]

lemma card_prod_univ (S : Finset (Fin n)) : (S ×ˢ (univ : Finset (Fin d))).card = S.card * d := by
  simp [Finset.card_product]

/-- (E3): `P(e(S, T) ≥ k) ≤ C(|S| d, k) (|T|/n)^k`. -/
lemma prob_edge_ge (hd : 0 < d) (S T : Finset (Fin n)) (k : ℕ) :
    bcmProb (fun σ : BiConfig n d => k ≤ σ.edgeCount S T) ≤
      ((S.card * d).choose k : ℝ) * ((T.card : ℝ) / n) ^ k := by
  have h := bcmProb_count_le (n := n) (d := d) (S ×ˢ univ) (T ×ˢ univ) k
  rw [card_prod_univ, card_prod_univ] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ((T.card * d : ℕ) : ℝ) / (n * d) = (T.card : ℝ) / n := by
    push_cast; rw [mul_div_mul_right _ _ hd']
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ext σ; rw [edgeCount_eq]

/-- (E2): `P(e(S, V) ≤ k) ≤ C(|S| d, |S| d - k) ((n - |V|)/n)^{|S| d - k}`. -/
lemma prob_edge_le (hd : 0 < d) (S V : Finset (Fin n)) (k : ℕ) :
    bcmProb (fun σ : BiConfig n d => σ.edgeCount S V ≤ k) ≤
      ((S.card * d).choose (S.card * d - k) : ℝ) *
        (((n : ℝ) - V.card) / n) ^ (S.card * d - k) := by
  classical
  have h := bcmProb_count_le (n := n) (d := d) (S ×ˢ univ) (Vᶜ ×ˢ univ) (S.card * d - k)
  rw [card_prod_univ, card_prod_univ, Finset.card_compl, Fintype.card_fin] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hV : V.card ≤ n := by simpa using Finset.card_le_univ V
  have e : (((n - V.card) * d : ℕ) : ℝ) / (n * d) = ((n : ℝ) - V.card) / n := by
    rw [Nat.cast_mul, Nat.cast_sub hV, mul_div_mul_right _ _ hd']
  rw [e] at h
  refine le_trans (bcmProb_mono ?_) h
  intro σ hσ
  rw [edgeCount_eq] at hσ
  have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ (univ : Finset (Fin d)))
    (p := fun x => σ x ∈ V ×ˢ (univ : Finset (Fin d)))
  rw [card_prod_univ] at hsplit
  have : ((S ×ˢ (univ : Finset (Fin d))).filter (fun x => ¬ σ x ∈ V ×ˢ (univ : Finset (Fin d)))) =
      ((S ×ˢ (univ : Finset (Fin d))).filter (fun x => σ x ∈ Vᶜ ×ˢ (univ : Finset (Fin d)))) := by
    ext x; simp [Finset.mem_product]
  rw [this] at hsplit
  omega

/-- (E1a): if `N(S) ∩ V ⊆ R` with `R ⊆ V`, every half-edge of `S` lands in `Vᶜ ∪ R`. -/
lemma prob_nbhd_sub (hd : 0 < d) (S V R : Finset (Fin n)) (hRV : R ⊆ V) :
    bcmProb (fun σ : BiConfig n d => σ.nbhd S ∩ V ⊆ R) ≤
      (((n : ℝ) - V.card + R.card) / n) ^ (S.card * d) := by
  classical
  have h := bcmProb_count_le (n := n) (d := d) (S ×ˢ univ) ((Vᶜ ∪ R) ×ˢ univ) (S.card * d)
  rw [card_prod_univ, card_prod_univ, Nat.choose_self, Nat.cast_one, one_mul] at h
  have hdisj : Disjoint Vᶜ R := by
    rw [Finset.disjoint_left]; intro x hx hxR; exact (Finset.mem_compl.1 hx) (hRV hxR)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hV : V.card ≤ n := by simpa using Finset.card_le_univ V
  have e : (((n - V.card + R.card) * d : ℕ) : ℝ) / (n * d) = ((n : ℝ) - V.card + R.card) / n := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hV, mul_div_mul_right _ _ hd']
  rw [e] at h
  refine le_trans (bcmProb_mono ?_) h
  intro σ hσ
  have : (S ×ˢ (univ : Finset (Fin d))).filter
      (fun x => σ x ∈ (Vᶜ ∪ R) ×ˢ (univ : Finset (Fin d))) = S ×ˢ (univ : Finset (Fin d)) := by
    apply Finset.filter_true_of_mem
    intro x hx
    rw [Finset.mem_product] at hx ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    by_cases hv : (σ x).1 ∈ V
    · apply Finset.mem_union_right
      apply hσ
      rw [Finset.mem_inter]
      refine ⟨?_, hv⟩
      unfold BiConfig.nbhd BiConfig.Adj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x.1, hx.1, x.2, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_compl.2 hv)
  rw [this, card_prod_univ]

/-- (E1b): `P(e(S, T) = 0) ≤ ((n - |S|)/n)^{|T| d}`. -/
lemma prob_edge_zero (hd : 0 < d) (S T : Finset (Fin n)) :
    bcmProb (fun σ : BiConfig n d => σ.edgeCount S T = 0) ≤
      (((n : ℝ) - S.card) / n) ^ (T.card * d) := by
  classical
  have h := bcmProb_count_inv_le (n := n) (d := d) (T ×ˢ univ) (Sᶜ ×ˢ univ) (T.card * d)
  rw [card_prod_univ, card_prod_univ, Nat.choose_self, Nat.cast_one, one_mul, Finset.card_compl,
    Fintype.card_fin] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have e : (((n - S.card) * d : ℕ) : ℝ) / (n * d) = ((n : ℝ) - S.card) / n := by
    rw [Nat.cast_mul, Nat.cast_sub hS, mul_div_mul_right _ _ hd']
  rw [e] at h
  refine le_trans (bcmProb_mono ?_) h
  intro σ hσ
  rw [edgeCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hσ
  have : (T ×ˢ (univ : Finset (Fin d))).filter
      (fun x => σ.symm x ∈ Sᶜ ×ˢ (univ : Finset (Fin d))) = T ×ˢ (univ : Finset (Fin d)) := by
    apply Finset.filter_true_of_mem
    intro y hy
    rw [Finset.mem_product] at hy ⊢
    refine ⟨Finset.mem_compl.2 (fun hS' => hσ (x := σ.symm y) ?_ ?_), Finset.mem_univ _⟩
    · rw [Finset.mem_product]; exact ⟨hS', Finset.mem_univ _⟩
    · rw [Equiv.apply_symm_apply, Finset.mem_product]; exact ⟨hy.1, Finset.mem_univ _⟩
  rw [this, card_prod_univ]

end RandRegSparse.P35


namespace RandRegSparse.P35R

open Real

/-- `x ↦ x (1 + log (N/x))` is monotone on `(0, N]`. -/
lemma F_mono {N x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    x * (1 + log (N / x)) ≤ y * (1 + log (N / y)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hN : 0 < N := lt_of_lt_of_le hy hyN
  have h1 : 0 ≤ log (N / y) := log_nonneg (by rw [le_div_iff₀ hy]; linarith)
  have h2 : log (N / x) = log (N / y) + log (y / x) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h3 : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos (by positivity)
  have h4 : x * (y / x - 1) = y - x := by field_simp
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 hx.le]

/-- `C(N, k) ≤ (eN/k)^k` in exponential form, for `k ≥ 1`. -/
lemma choose_le_exp_k (N k : ℕ) (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ exp (k * (1 + log (N / k))) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k N
  have h2 : (k : ℝ) ^ k / k.factorial ≤ exp k := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : (N : ℝ) ^ k / k.factorial = (N / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
    rw [div_pow]; field_simp
  have h4 : (N / k : ℝ) ^ k = exp (k * log (N / k)) := by
    rw [← log_pow, exp_log (by positivity)]
  calc (N.choose k : ℝ) ≤ (N / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := h1.trans h3.le
    _ ≤ (N / k : ℝ) ^ k * exp k := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = exp (k * (1 + log (N / k))) := by rw [h4, ← exp_add]; ring_nf

/-- `C(N, k) ≤ exp(y (1 + log (N/y)))` for any real `y` with `k ≤ y ≤ N`, `y > 0`. -/
lemma choose_le_exp (N k : ℕ) {y : ℝ} (hy : 0 < y) (hky : (k : ℝ) ≤ y) (hyN : y ≤ N) :
    (N.choose k : ℝ) ≤ exp (y * (1 + log (N / y))) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Nat.choose_zero_right, Nat.cast_one]
    apply one_le_exp
    have : 0 ≤ log (N / y) := log_nonneg (by rw [le_div_iff₀ hy]; linarith)
    positivity
  · refine (choose_le_exp_k N k hk).trans (exp_le_exp.2 ?_)
    exact F_mono (by exact_mod_cast hk) hky hyN

/-- `x^k = exp(k log x)` for `x > 0`. -/
lemma pow_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = exp (k * log x) := by
  rw [← log_pow, exp_log (by positivity)]

/-- For `0 ≤ x ≤ y < 1`-type bases: `x^k ≤ exp(-k * Λ)` whenever `log x ≤ -Λ` -/
lemma pow_le_exp_of_log_le {x Λ : ℝ} (hx : 0 ≤ x) (h : 0 < x → log x ≤ -Λ) (k : ℕ) (hk : 1 ≤ k) :
    x ^ k ≤ exp (-(k * Λ)) := by
  rcases hx.lt_or_eq with hx | hx
  · rw [pow_eq_exp hx]
    apply exp_le_exp.2
    have := h hx
    have hk' : (0 : ℝ) ≤ k := by positivity
    nlinarith
  · rw [← hx, zero_pow (by omega)]; positivity

lemma log_div_le_L {n a : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) (ha : ε * n ≤ a) :
    log ((n : ℝ) / a) ≤ log (1 / ε) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) ha
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ ha' hε]; linarith

/-- Regime II (little waste of supply), per `a = |S|`. -/
lemma regII {n a d m : ℕ} {β ε δ L ℓ p : ℝ} (hn : 1 ≤ n) (han : a ≤ n) (hd : 1 ≤ d)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε) (haε : ε * n ≤ a) (hlog : log ((n : ℝ) / a) ≤ L)
    (hm : p * n ≤ m) (hmn : m ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hℓ : ℓ = log (1 / (1 - p)))
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hcond : δ * L / 8 ≤ (1 - β) * d * ℓ - β * d * (1 + log (1 / β)) - 1 - L) :
    (n.choose a : ℝ) * (((a * d).choose (a * d - ⌊β * a * d⌋₊) : ℝ) *
      (((n : ℝ) - m) / n) ^ (a * d - ⌊β * a * d⌋₊)) ≤ exp (-(δ * n * ε * L) / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) haε
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < 1 - p := by linarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]; apply log_nonneg; rw [le_div_iff₀ hq]; linarith
  set y : ℝ := β * a * d with hy
  have hy0 : 0 < y := by positivity
  have hk' : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyN : y ≤ ((a * d : ℕ) : ℝ) := by
    push_cast; rw [hy]; nlinarith [mul_pos ha' (by linarith : (0:ℝ) < d)]
  have hkN : ⌊y⌋₊ ≤ a * d := by exact_mod_cast hk'.trans hyN
  have hC1 : ((a * d).choose (a * d - ⌊y⌋₊) : ℝ) ≤ exp (y * (1 + log (1 / β))) := by
    rw [Nat.choose_symm hkN]
    refine (choose_le_exp (a * d) ⌊y⌋₊ hy0 hk' hyN).trans (le_of_eq ?_)
    congr 3
    push_cast; rw [hy]; field_simp
  have hj : ((a * d - ⌊y⌋₊ : ℕ) : ℝ) ≥ (1 - β) * a * d := by
    rw [Nat.cast_sub hkN]; push_cast; nlinarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hbase0 : 0 ≤ ((n : ℝ) - m) / n := div_nonneg (by linarith) hn'.le
  have hbase1 : ((n : ℝ) - m) / n ≤ 1 - p := by
    rw [div_le_iff₀ hn']; nlinarith
  have hl : log (1 - p) = -ℓ := by rw [hℓ, one_div, log_inv, neg_neg]
  have hP : (((n : ℝ) - m) / n) ^ (a * d - ⌊y⌋₊) ≤ exp (-((1 - β) * a * d * ℓ)) := by
    calc (((n : ℝ) - m) / n) ^ (a * d - ⌊y⌋₊) ≤ (1 - p) ^ (a * d - ⌊y⌋₊) :=
          pow_le_pow_left₀ hbase0 hbase1 _
      _ = exp (((a * d - ⌊y⌋₊ : ℕ) : ℝ) * log (1 - p)) := pow_eq_exp hq _
      _ ≤ exp (-((1 - β) * a * d * ℓ)) := by
          apply exp_le_exp.2
          rw [hl]; nlinarith
  have hCn : (n.choose a : ℝ) ≤ exp (a * (1 + L)) := by
    refine (choose_le_exp n a ha' le_rfl (by exact_mod_cast han)).trans ?_
    exact exp_le_exp.2 (by nlinarith)
  have hX : (a : ℝ) * (1 + L) + y * (1 + log (1 / β)) + -((1 - β) * a * d * ℓ) ≤
      -(δ * n * ε * L) / 8 := by
    have e : (a : ℝ) * (1 + L) + y * (1 + log (1 / β)) + -((1 - β) * a * d * ℓ) =
        a * (1 + L + β * d * (1 + log (1 / β)) - (1 - β) * d * ℓ) := by rw [hy]; ring
    rw [e]
    have hX : 1 + L + β * d * (1 + log (1 / β)) - (1 - β) * d * ℓ ≤ -(δ * L / 8) := by linarith
    have hX0 : -(δ * L / 8) ≤ 0 := by have := mul_nonneg hδ hL; linarith
    have h1 := mul_le_mul_of_nonpos_right haε (hX.trans hX0)
    have h2 : (ε * n) * (1 + L + β * d * (1 + log (1 / β)) - (1 - β) * d * ℓ) ≤
        (ε * n) * (-(δ * L / 8)) := mul_le_mul_of_nonneg_left hX (by positivity)
    have e2 : (ε * n) * (-(δ * L / 8)) = -(δ * n * ε * L) / 8 := by ring
    linarith
  calc (n.choose a : ℝ) * (((a * d).choose (a * d - ⌊y⌋₊) : ℝ) *
        (((n : ℝ) - m) / n) ^ (a * d - ⌊y⌋₊))
      ≤ exp (a * (1 + L)) * (exp (y * (1 + log (1 / β))) * exp (-((1 - β) * a * d * ℓ))) := by
        apply mul_le_mul hCn _ (by positivity) (by positivity)
        exact mul_le_mul hC1 hP (by positivity) (by positivity)
    _ = exp ((a : ℝ) * (1 + L) + y * (1 + log (1 / β)) + -((1 - β) * a * d * ℓ)) := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-(δ * n * ε * L) / 8) := exp_le_exp.2 hX

/-- Regime III (no edge congestion), per `a = |S|`. -/
lemma regIII {n a d m : ℕ} {β ε δ L p : ℝ} (hn : 1 ≤ n) (han : a ≤ n) (hd : 1 ≤ d)
    (hmn : m ≤ n) (hβ0 : 0 < β) (hε : 0 < ε) (haε : ε * n ≤ a)
    (hΛ : L / 8 ≤ log ((n : ℝ) / a)) (hβd : 8 ≤ β * d)
    (hc1 : 2 + δ * L / 8 ≤ β * d * L / 32) (hc2 : 2 * (1 + log (1 / β)) ≤ L / 8)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (n.choose a : ℝ) * ((m.choose ⌊p * (a - ε * n)⌋₊ : ℝ) *
      (((a * d).choose (⌊β * a * d⌋₊ + 1) : ℝ) *
        ((⌊p * (a - ε * n)⌋₊ : ℝ) / n) ^ (⌊β * a * d⌋₊ + 1))) ≤ exp (-(δ * n * ε * L) / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) haε
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  set t := ⌊p * (a - ε * n)⌋₊ with ht
  set k := ⌊β * a * d⌋₊ + 1 with hk
  rcases Nat.eq_zero_or_pos t with ht0 | ht0
  · rw [ht0]; simp only [Nat.cast_zero, zero_div]
    rw [zero_pow (by omega), mul_zero, mul_zero, mul_zero]; positivity
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hta : (t : ℝ) ≤ a := by
    have h1 : (t : ℝ) ≤ p * (a - ε * n) := Nat.floor_le (by
      by_contra h; push_neg at h
      have : t = 0 := Nat.floor_eq_zero.2 (by linarith)
      omega)
    have hpos : 0 ≤ (a : ℝ) - ε * n := by linarith
    have : p * (a - ε * n) ≤ a - ε * n := mul_le_of_le_one_left hpos hp1
    have : 0 ≤ ε * n := by positivity
    linarith
  set Λ := log ((n : ℝ) / a) with hΛdef
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  -- C(m, t) ≤ C(n, t) ≤ exp(a (1 + Λ))
  have hCm : (m.choose t : ℝ) ≤ exp (a * (1 + Λ)) := by
    have h1 : (m.choose t : ℝ) ≤ n.choose t := by exact_mod_cast Nat.choose_le_choose t hmn
    exact h1.trans (choose_le_exp n t ha' hta han')
  have hCn : (n.choose a : ℝ) ≤ exp (a * (1 + Λ)) := choose_le_exp n a ha' le_rfl han'
  -- the half-edge factor
  have hk1 : 1 ≤ k := by omega
  have hkβ : β * a * d < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hCk : ((a * d).choose k : ℝ) ≤ exp (k * (1 + log (((a * d : ℕ) : ℝ) / k))) :=
    choose_le_exp_k (a * d) k hk1
  have htn : (0 : ℝ) < (t : ℝ) / n := by positivity
  have hpow : ((t : ℝ) / n) ^ k = exp (k * log ((t : ℝ) / n)) := pow_eq_exp htn k
  have hl1 : log (((a * d : ℕ) : ℝ) / k) ≤ log (1 / β) := by
    have had : (0 : ℝ) < ((a * d : ℕ) : ℝ) := by push_cast; nlinarith
    apply log_le_log (div_pos had hk')
    rw [div_le_div_iff₀ hk' hβ0]; push_cast
    have : (a : ℝ) * d * β = β * a * d := by ring
    linarith
  have hl2 : log ((t : ℝ) / n) ≤ -Λ := by
    rw [hΛdef, ← log_inv, inv_div]
    exact log_le_log htn (div_le_div_of_nonneg_right hta hn'.le)
  have hhalf : 1 + log (1 / β) - Λ ≤ -(Λ / 2) := by linarith
  have hE : (k : ℝ) * (1 + log (((a * d : ℕ) : ℝ) / k)) + k * log ((t : ℝ) / n) ≤
      -(β * a * d * (Λ / 2)) := by
    have h1 : (k : ℝ) * (1 + log (((a * d : ℕ) : ℝ) / k)) + k * log ((t : ℝ) / n) ≤
        k * (1 + log (1 / β) - Λ) := by
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hl1 1) hl2) hk'.le
      linarith
    have h2 : (k : ℝ) * (1 + log (1 / β) - Λ) ≤ k * (-(Λ / 2)) :=
      mul_le_mul_of_nonneg_left hhalf hk'.le
    have h3 : (k : ℝ) * (-(Λ / 2)) ≤ β * a * d * (-(Λ / 2)) :=
      mul_le_mul_of_nonpos_right hkβ.le (by linarith)
    linarith
  have hfin : (a : ℝ) * (1 + Λ) + (a * (1 + Λ) + -(β * a * d * (Λ / 2))) ≤
      -(δ * n * ε * L) / 8 := by
    have e : (a : ℝ) * (1 + Λ) + (a * (1 + Λ) + -(β * a * d * (Λ / 2))) =
        a * (2 + 2 * Λ - β * d * Λ / 2) := by ring
    rw [e]
    have h1 : 2 + 2 * Λ - β * d * Λ / 2 ≤ 2 - β * d * Λ / 4 := by
      have := mul_le_mul_of_nonneg_right hβd hΛ0
      linarith
    have h2 : 2 - β * d * Λ / 4 ≤ 2 - β * d * L / 32 := by
      have := mul_le_mul_of_nonneg_left hΛ (by linarith : (0:ℝ) ≤ β * d)
      linarith
    have hX : 2 + 2 * Λ - β * d * Λ / 2 ≤ -(δ * L / 8) := by linarith
    have hX0 : -(δ * L / 8) ≤ 0 := by have := mul_nonneg hδ hL; linarith
    have h3 := mul_le_mul_of_nonpos_right haε (hX.trans hX0)
    have h4 : (ε * n) * (2 + 2 * Λ - β * d * Λ / 2) ≤ (ε * n) * (-(δ * L / 8)) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have e2 : (ε * n) * (-(δ * L / 8)) = -(δ * n * ε * L) / 8 := by ring
    linarith
  calc (n.choose a : ℝ) * ((m.choose t : ℝ) * (((a * d).choose k : ℝ) * ((t : ℝ) / n) ^ k))
      ≤ exp (a * (1 + Λ)) * (exp (a * (1 + Λ)) *
          (exp (k * (1 + log (((a * d : ℕ) : ℝ) / k))) * exp (k * log ((t : ℝ) / n)))) := by
        rw [← hpow]
        apply mul_le_mul hCn _ (by positivity) (by positivity)
        apply mul_le_mul hCm _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hCk (by positivity)
    _ = exp ((a : ℝ) * (1 + Λ) + (a * (1 + Λ) + ((k : ℝ) * (1 + log (((a * d : ℕ) : ℝ) / k)) +
          k * log ((t : ℝ) / n)))) := by
        rw [← exp_add, ← exp_add, ← exp_add]
    _ ≤ exp (-(δ * n * ε * L) / 8) := by
        apply exp_le_exp.2
        linarith

/-- Regime I-a (moderately large `S`, supply-side count), per `a = |S|`. -/
lemma regIa {n a d m : ℕ} {ε δ L ℓ p : ℝ} (hn : 1 ≤ n) (han : a ≤ n)
    (hm : p * n ≤ m) (hmn : m ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hℓ : ℓ = log (1 / (1 - p)))
    (hε : 0 < ε) (haε : ε * n ≤ a) (hΛ : log ((n : ℝ) / a) ≤ L / 8)
    (hs : p * ((a : ℝ) / n) ≤ (1 - p) * ℓ / 4) (hdℓ : (1 + δ) * L ≤ d * ℓ) (hL4 : 4 ≤ L)
    (hδ : 0 ≤ δ) :
    (n.choose a : ℝ) * ((m.choose ⌊p * (a - ε * n)⌋₊ : ℝ) *
      (((n : ℝ) - m + ⌊p * (a - ε * n)⌋₊) / n) ^ (a * d)) ≤ exp (-(δ * n * ε * L) / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) haε
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hq : 0 < 1 - p := by linarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]; apply log_nonneg; rw [le_div_iff₀ hq]; linarith
  set r := ⌊p * (a - ε * n)⌋₊ with hr
  have hr_le : (r : ℝ) ≤ p * (a - ε * n) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero]
      have : 0 ≤ (a : ℝ) - ε * n := by linarith
      positivity
    · exact Nat.floor_le (by
        by_contra h; push_neg at h
        have : r = 0 := Nat.floor_eq_zero.2 (by linarith)
        omega)
  have hra : (r : ℝ) ≤ a := by
    have hpos : 0 ≤ (a : ℝ) - ε * n := by linarith
    have : p * (a - ε * n) ≤ a - ε * n := mul_le_of_le_one_left hpos hp1.le
    have : 0 ≤ ε * n := by positivity
    linarith
  set Λ := log ((n : ℝ) / a) with hΛdef
  have hCm : (m.choose r : ℝ) ≤ exp (a * (1 + Λ)) := by
    have h1 : (m.choose r : ℝ) ≤ n.choose r := by exact_mod_cast Nat.choose_le_choose r hmn
    exact h1.trans (choose_le_exp n r ha' hra han')
  have hCn : (n.choose a : ℝ) ≤ exp (a * (1 + Λ)) := choose_le_exp n a ha' le_rfl han'
  -- base
  set s : ℝ := (a : ℝ) / n with hsdef
  have hb0 : 0 ≤ ((n : ℝ) - m + r) / n := by
    have : (0 : ℝ) ≤ r := by positivity
    exact div_nonneg (by linarith) hn'.le
  have hqs : 0 < 1 - p + p * s := by
    have : 0 ≤ p * s := by positivity
    linarith
  have hb1 : ((n : ℝ) - m + r) / n ≤ 1 - p + p * s := by
    rw [div_le_iff₀ hn', hsdef]
    have e : (1 - p + p * ((a : ℝ) / n)) * n = n - p * n + p * a := by field_simp
    rw [e]
    have : p * (a - ε * n) ≤ p * a := by
      have : 0 ≤ p * (ε * n) := by positivity
      linarith
    linarith
  have hlog : log (1 - p + p * s) ≤ -ℓ + p * s / (1 - p) := by
    have e : 1 - p + p * s = (1 - p) * (1 + p * s / (1 - p)) := by field_simp
    have h1 : 0 < 1 + p * s / (1 - p) := by
      have : 0 ≤ p * s / (1 - p) := by positivity
      linarith
    rw [e, log_mul hq.ne' h1.ne']
    have h2 : log (1 + p * s / (1 - p)) ≤ p * s / (1 - p) := by
      have := log_le_sub_one_of_pos h1; linarith
    have h3 : log (1 - p) = -ℓ := by rw [hℓ, one_div, log_inv, neg_neg]
    linarith
  have hps : p * s / (1 - p) ≤ ℓ / 4 := by
    rw [div_le_iff₀ hq]; linarith
  have hpow : (((n : ℝ) - m + r) / n) ^ (a * d) ≤ exp (a * d * (-ℓ + ℓ / 4)) := by
    calc (((n : ℝ) - m + r) / n) ^ (a * d) ≤ (1 - p + p * s) ^ (a * d) :=
          pow_le_pow_left₀ hb0 hb1 _
      _ = exp (((a * d : ℕ) : ℝ) * log (1 - p + p * s)) := pow_eq_exp hqs _
      _ ≤ exp (a * d * (-ℓ + ℓ / 4)) := by
          apply exp_le_exp.2
          push_cast
          have had : (0 : ℝ) ≤ a * d := by positivity
          have := mul_le_mul_of_nonneg_left (hlog.trans (by linarith : -ℓ + p * s / (1 - p) ≤
            -ℓ + ℓ / 4)) had
          linarith
  have hfin : (a : ℝ) * (1 + Λ) + (a * (1 + Λ) + a * d * (-ℓ + ℓ / 4)) ≤ -(δ * n * ε * L) / 8 := by
    have e : (a : ℝ) * (1 + Λ) + (a * (1 + Λ) + a * d * (-ℓ + ℓ / 4)) =
        a * (2 + 2 * Λ - 3 / 4 * (d * ℓ)) := by ring
    rw [e]
    have hX : 2 + 2 * Λ - 3 / 4 * (d * ℓ) ≤ -(δ * L / 8) := by
      have := mul_nonneg hδ (by linarith : (0:ℝ) ≤ L)
      nlinarith
    have hX0 : -(δ * L / 8) ≤ 0 := by have := mul_nonneg hδ (by linarith : (0:ℝ) ≤ L); linarith
    have h3 := mul_le_mul_of_nonpos_right haε (hX.trans hX0)
    have h4 : (ε * n) * (2 + 2 * Λ - 3 / 4 * (d * ℓ)) ≤ (ε * n) * (-(δ * L / 8)) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have e2 : (ε * n) * (-(δ * L / 8)) = -(δ * n * ε * L) / 8 := by ring
    linarith
  calc (n.choose a : ℝ) * ((m.choose r : ℝ) * (((n : ℝ) - m + r) / n) ^ (a * d))
      ≤ exp (a * (1 + Λ)) * (exp (a * (1 + Λ)) * exp (a * d * (-ℓ + ℓ / 4))) := by
        apply mul_le_mul hCn _ (by positivity) (by positivity)
        exact mul_le_mul hCm hpow (by positivity) (by positivity)
    _ = exp ((a : ℝ) * (1 + Λ) + (a * (1 + Λ) + a * d * (-ℓ + ℓ / 4))) := by
        rw [← exp_add, ← exp_add]
    _ ≤ exp (-(δ * n * ε * L) / 8) := exp_le_exp.2 hfin

/-- Regime I-b (large `S`, demand-side count), per `a = |S|`. -/
lemma regIb {n a d m : ℕ} {ε δ L ℓ p s₂ : ℝ} (hn : 1 ≤ n) (han : a ≤ n) (hd : 1 ≤ d)
    (hm : p * n ≤ m) (hm2 : (m : ℝ) < p * n + 1) (hp0 : 0 < p) (hℓ0 : 0 < ℓ)
    (hε : 0 < ε) (hs20 : 0 < s₂) (hs21 : s₂ < 1) (has : s₂ * n < a)
    (hd1 : 2 * (1 + 1 / p) ≤ d) (hd2 : 4 * (1 / p + 1 + log 2) ≤ d * s₂)
    (hdℓ : (1 + δ) * L ≤ d * ℓ) (hε2 : ε * ℓ / (2 * p) ≤ exp (-(ℓ / (2 * p))) * s₂)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    (n.choose a : ℝ) * ((m.choose ⌈p * ((n : ℝ) - a + ε * n)⌉₊ : ℝ) *
      (((n : ℝ) - a) / n) ^ (⌈p * ((n : ℝ) - a + ε * n)⌉₊ * d)) ≤ exp (-(δ * n * ε * L) / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  set t := ⌈p * ((n : ℝ) - a + ε * n)⌉₊ with ht
  have htpos : 0 < p * ((n : ℝ) - a + ε * n) := by
    have : 0 < ε * n := by positivity
    have : 0 < (n : ℝ) - a + ε * n := by linarith
    positivity
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 htpos))
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htge : p * ((n : ℝ) - a + ε * n) ≤ t := Nat.le_ceil _
  rcases Nat.eq_or_lt_of_le han with hna | hna
  · -- `a = n`: the base vanishes
    rw [hna, sub_self, zero_div, zero_pow (by positivity : t * d ≠ 0)]
    simp only [mul_zero]; positivity
  set b := n - a with hb
  have hb1 : 1 ≤ b := by omega
  have hbR : ((n : ℝ) - a) = b := by rw [hb, Nat.cast_sub han]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbn : (b : ℝ) ≤ n := by rw [← hbR]; linarith [show (0:ℝ) ≤ a from by positivity]
  rw [hbR] at htge ⊢
  set Λ := log ((n : ℝ) / b) with hΛdef
  have hblt : (b : ℝ) < (1 - s₂) * n := by rw [← hbR]; linarith
  have hΛs : s₂ ≤ Λ := by
    have h1 : 1 / (1 - s₂) ≤ (n : ℝ) / b := by
      rw [div_le_div_iff₀ (by linarith) hb']; linarith
    have h2 : log (1 / (1 - s₂)) ≤ Λ := log_le_log (by apply div_pos one_pos; linarith) h1
    have h3 : log (1 - s₂) ≤ -s₂ := by have := log_le_sub_one_of_pos (by linarith : 0 < 1 - s₂); linarith
    rw [one_div, log_inv] at h2
    linarith
  have hΛ0 : 0 ≤ Λ := hs20.le.trans hΛs
  -- binomials
  have hCn : (n.choose a : ℝ) ≤ exp (b * (1 + Λ)) := by
    rw [← Nat.choose_symm han]
    exact choose_le_exp n b hb' le_rfl hbn
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hpb : p * b ≤ t := by
    have : 0 ≤ p * (ε * n) := by positivity
    have e : p * ((b : ℝ) + ε * n) = p * b + p * (ε * n) := by ring
    linarith
  have hmt : (m : ℝ) / t ≤ 2 * n / b := by
    rw [div_le_div_iff₀ (by linarith) hb']
    have h1 : (m : ℝ) * b ≤ (p * n + 1) * b := mul_le_mul_of_nonneg_right hm2.le hb'.le
    have h2 : p * n * b ≤ n * t := by
      have := mul_le_mul_of_nonneg_left hpb hn'.le; linarith
    have h3 : (b : ℝ) ≤ n * t := hbn.trans (le_mul_of_one_le_right hn'.le ht')
    have e : (p * n + 1) * (b : ℝ) = p * n * b + b := by ring
    have e2 : 2 * (n : ℝ) * t = n * t + n * t := by ring
    linarith
  have hCm : (m.choose t : ℝ) ≤ exp (t * (1 + log 2 + Λ)) := by
    refine (choose_le_exp_k m t ht1).trans (exp_le_exp.2 ?_)
    have h1 : log ((m : ℝ) / t) ≤ log (2 * n / b) := log_le_log (by positivity) hmt
    have h2 : log (2 * (n : ℝ) / b) = log 2 + Λ := by
      rw [mul_div_assoc, log_mul (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left (add_le_add_left (h1.trans h2.le) 1) (by positivity : (0:ℝ) ≤ t)
    linarith
  have hpow : ((b : ℝ) / n) ^ (t * d) = exp ((t * d : ℕ) * (-Λ)) := by
    rw [pow_eq_exp (by positivity), hΛdef, ← log_inv, inv_div]
  -- exponent
  have hE : (b : ℝ) * (1 + Λ) + (t * (1 + log 2 + Λ) + ((t * d : ℕ) : ℝ) * (-Λ)) ≤
      -(p * (b + ε * n) * d * Λ / 4) := by
    have h1 : (b : ℝ) * (1 + Λ) ≤ t / p * (1 + Λ) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [le_div_iff₀ hp0]; linarith
    have hC : 1 / p + 1 + log 2 ≤ d * Λ / 4 := by
      have := mul_le_mul_of_nonneg_left hΛs (by positivity : (0:ℝ) ≤ d); linarith
    have hD : (1 + 1 / p) * Λ ≤ d * Λ / 2 := by
      have := mul_le_mul_of_nonneg_right hd1 hΛ0; linarith
    have e : t / p * (1 + Λ) + (t * (1 + log 2 + Λ) + ((t * d : ℕ) : ℝ) * (-Λ)) =
        t * ((1 / p + 1 + log 2) + (1 + 1 / p) * Λ - d * Λ) := by push_cast; ring
    have h2 : (t : ℝ) * ((1 / p + 1 + log 2) + (1 + 1 / p) * Λ - d * Λ) ≤ t * (-(d * Λ / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : p * (b + ε * n) * d * Λ / 4 ≤ t * (d * Λ / 4) := by
      have hpos : 0 ≤ (d : ℝ) * Λ / 4 := by positivity
      have := mul_le_mul_of_nonneg_right htge hpos
      have e4 : p * ((b : ℝ) + ε * n) * d * Λ / 4 = p * (b + ε * n) * (d * Λ / 4) := by ring
      rw [e4]; exact this
    linarith
  have hkey : (n : ℝ) * ε * ℓ / (2 * p) ≤ (b + ε * n) * Λ := by
    by_cases hc : ℓ / (2 * p) ≤ Λ
    · have h1 : ε * n * (ℓ / (2 * p)) ≤ ε * n * Λ := mul_le_mul_of_nonneg_left hc (by positivity)
      have h2 : 0 ≤ (b : ℝ) * Λ := by positivity
      have e : (n : ℝ) * ε * ℓ / (2 * p) = ε * n * (ℓ / (2 * p)) := by ring
      have e' : ((b : ℝ) + ε * n) * Λ = b * Λ + ε * n * Λ := by ring
      linarith
    · push_neg at hc
      have h1 : (n : ℝ) / b < exp (ℓ / (2 * p)) := by
        rw [← exp_log (by positivity : (0:ℝ) < n / b)]; exact exp_lt_exp.2 hc
      have h2 : (n : ℝ) * exp (-(ℓ / (2 * p))) ≤ b := by
        rw [div_lt_iff₀ hb'] at h1
        have : (n : ℝ) * exp (-(ℓ / (2 * p))) * exp (ℓ / (2 * p)) = n := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        have hpos := exp_pos (ℓ / (2 * p))
        by_contra hcon; push_neg at hcon
        have := mul_lt_mul_of_pos_right hcon hpos
        linarith
      have h3 : (n : ℝ) * exp (-(ℓ / (2 * p))) * s₂ ≤ b * Λ :=
        mul_le_mul h2 hΛs hs20.le hb'.le
      have h4 : (n : ℝ) * (ε * ℓ / (2 * p)) ≤ n * (exp (-(ℓ / (2 * p))) * s₂) :=
        mul_le_mul_of_nonneg_left hε2 hn'.le
      have h5 : 0 ≤ ε * n * Λ := by positivity
      have e : (n : ℝ) * ε * ℓ / (2 * p) = n * (ε * ℓ / (2 * p)) := by ring
      have e' : ((b : ℝ) + ε * n) * Λ = b * Λ + ε * n * Λ := by ring
      have e'' : (n : ℝ) * (exp (-(ℓ / (2 * p))) * s₂) = n * exp (-(ℓ / (2 * p))) * s₂ := by ring
      linarith
  have hfin : -(p * (b + ε * n) * d * Λ / 4) ≤ -(δ * n * ε * L) / 8 := by
    have hmain : δ * n * ε * L / 8 * ℓ ≤ p * (b + ε * n) * d * Λ / 4 * ℓ := by
      have h1 : 0 ≤ (b + ε * n) * Λ := by positivity
      have h2 : (1 + δ) * L * ((b + ε * n) * Λ) ≤ d * ℓ * ((b + ε * n) * Λ) :=
        mul_le_mul_of_nonneg_right hdℓ h1
      have h3 : (1 + δ) * L * ((n : ℝ) * ε * ℓ / (2 * p)) ≤ (1 + δ) * L * ((b + ε * n) * Λ) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      have e1 : p * (b + ε * n) * d * Λ / 4 * ℓ = p / 4 * (d * ℓ * ((b + ε * n) * Λ)) := by ring
      have e2 : (1 + δ) * L * ((n : ℝ) * ε * ℓ / (2 * p)) = (1 + δ) * L * n * ε * ℓ / (2 * p) := by
        ring
      have h4 : δ * n * ε * L / 8 * ℓ ≤ p / 4 * ((1 + δ) * L * n * ε * ℓ / (2 * p)) := by
        have e3 : p / 4 * ((1 + δ) * L * n * ε * ℓ / (2 * p)) = (1 + δ) * L * n * ε * ℓ / 8 := by
          field_simp; ring
        rw [e3]
        have : 0 ≤ L * n * ε * ℓ := by positivity
        have e5 : (1 + δ) * L * n * ε * ℓ / 8 = δ * n * ε * L / 8 * ℓ + L * n * ε * ℓ / 8 := by ring
        linarith
      have h5 : p / 4 * ((1 + δ) * L * n * ε * ℓ / (2 * p)) ≤ p / 4 * (d * ℓ * ((b + ε * n) * Λ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← e2]; linarith
      linarith
    have := le_of_mul_le_mul_right hmain hℓ0
    linarith
  calc (n.choose a : ℝ) * ((m.choose t : ℝ) * ((b : ℝ) / n) ^ (t * d))
      ≤ exp (b * (1 + Λ)) * (exp (t * (1 + log 2 + Λ)) * exp ((t * d : ℕ) * (-Λ))) := by
        rw [← hpow]
        apply mul_le_mul hCn _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hCm (by positivity)
    _ = exp ((b : ℝ) * (1 + Λ) + (t * (1 + log 2 + Λ) + ((t * d : ℕ) : ℝ) * (-Λ))) := by
        rw [← exp_add, ← exp_add]
    _ ≤ exp (-(δ * n * ε * L) / 8) := exp_le_exp.2 (by linarith)

end RandRegSparse.P35R


namespace RandRegSparse.P35

open Finset

variable {n d : ℕ}

lemma union_bound {ι : Type*} (s : Finset ι) (A : ι → BiConfig n d → Prop) (B : ℝ)
    (h : ∀ i ∈ s, bcmProb (A i) ≤ B) : bcmProb (fun σ => ∃ i ∈ s, A i σ) ≤ s.card * B := by
  refine (bcmProb_exists_le s A).trans ?_
  calc ∑ i ∈ s, bcmProb (A i) ≤ ∑ i ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [sum_const, nsmul_eq_mul]

lemma edgeCount_mono (σ : BiConfig n d) (S : Finset (Fin n)) {T T' : Finset (Fin n)}
    (h : T ⊆ T') : σ.edgeCount S T ≤ σ.edgeCount S T' := by
  unfold BiConfig.edgeCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma edgeCount_nbhd (σ : BiConfig n d) (S V : Finset (Fin n)) :
    σ.edgeCount S V ≤ σ.edgeCount S (σ.nbhd S ∩ V) := by
  unfold BiConfig.edgeCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine ⟨hx.1, Finset.mem_inter.2 ⟨?_, hx.2⟩⟩
  unfold BiConfig.nbhd BiConfig.Adj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x.1, hx.1, x.2, rfl⟩

lemma edgeCount_eq_zero (σ : BiConfig n d) (S T : Finset (Fin n))
    (h : ∀ j ∈ T, j ∉ σ.nbhd S) : σ.edgeCount S T = 0 := by
  unfold BiConfig.edgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  apply h _ hx.2
  unfold BiConfig.nbhd BiConfig.Adj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x.1, hx.1, x.2, rfl⟩

/-- The bad event for supply sets of size `a`. -/
def BadA (n d : ℕ) (V : Finset (Fin n)) (p ε : ℝ) (a : ℕ) (σ : BiConfig n d) : Prop :=
  ∃ S : Finset (Fin n), S.card = a ∧ (((σ.nbhd S) ∩ V).card : ℝ) < p * ((a : ℝ) - ε * n)

lemma card_powersetCard_univ (a : ℕ) :
    ((powersetCard a (univ : Finset (Fin n))).card : ℝ) = (n.choose a : ℝ) := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- Small `S`: the bad event splits into "waste" and "congestion". -/
lemma prob_small (hd : 1 ≤ d) (V : Finset (Fin n)) {p ε β : ℝ} (hp0 : 0 < p) (hε : 0 ≤ ε) (a : ℕ)
    (han : a ≤ n) (hm : p * n ≤ V.card) :
    bcmProb (BadA n d V p ε a) ≤
      (n.choose a : ℝ) * (((a * d).choose (a * d - ⌊β * a * d⌋₊) : ℝ) *
        (((n : ℝ) - V.card) / n) ^ (a * d - ⌊β * a * d⌋₊)) +
      (n.choose a : ℝ) * ((V.card.choose ⌊p * (a - ε * n)⌋₊ : ℝ) *
        (((a * d).choose (⌊β * a * d⌋₊ + 1) : ℝ) *
          ((⌊p * (a - ε * n)⌋₊ : ℝ) / n) ^ (⌊β * a * d⌋₊ + 1))) := by
  have hd0 : 0 < d := hd
  set k' := ⌊β * a * d⌋₊
  set t := ⌊p * (a - ε * n)⌋₊
  have hsub : ∀ σ, BadA n d V p ε a σ →
      (∃ S ∈ powersetCard a (univ : Finset (Fin n)), σ.edgeCount S V ≤ k') ∨
      (∃ S ∈ powersetCard a (univ : Finset (Fin n)),
        ∃ T ∈ powersetCard t V, k' + 1 ≤ σ.edgeCount S T) := by
    intro σ ⟨S, hS, hbad⟩
    have hSmem : S ∈ powersetCard a (univ : Finset (Fin n)) := by
      rw [mem_powersetCard]; exact ⟨subset_univ _, hS⟩
    by_cases hw : σ.edgeCount S V ≤ k'
    · exact Or.inl ⟨S, hSmem, hw⟩
    · right
      push_neg at hw
      have hT0 : (σ.nbhd S ∩ V).card ≤ t := by
        apply Nat.le_floor; exact hbad.le
      have htm : t ≤ V.card := by
        have h1 : (t : ℝ) ≤ V.card := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0]; simp
          · have := Nat.floor_le (a := p * (a - ε * n)) (by
              by_contra h; push_neg at h
              have : t = 0 := Nat.floor_eq_zero.2 (by linarith)
              omega)
            have han' : (a : ℝ) ≤ n := by exact_mod_cast han
            have hpa : p * ((a : ℝ) - ε * n) ≤ p * n := by
              apply mul_le_mul_of_nonneg_left _ hp0.le
              have : 0 ≤ ε * n := by positivity
              linarith
            linarith
        exact_mod_cast h1
      obtain ⟨T, hT0T, hTV, hTcard⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.inter_subset_right) hT0 htm
      refine ⟨S, hSmem, T, mem_powersetCard.2 ⟨hTV, hTcard⟩, ?_⟩
      exact (Nat.succ_le_of_lt hw).trans ((edgeCount_nbhd σ S V).trans (edgeCount_mono σ S hT0T))
  refine (bcmProb_mono hsub).trans ((bcmProb_or_le _ _).trans (add_le_add ?_ ?_))
  · rw [← card_powersetCard_univ]
    apply union_bound
    intro S hS
    have hSa := (mem_powersetCard.1 hS).2
    have := prob_edge_le hd0 S V k'
    rwa [hSa] at this
  · rw [← card_powersetCard_univ]
    apply union_bound
    intro S hS
    have hSa := (mem_powersetCard.1 hS).2
    have h2 := union_bound (n := n) (d := d) (powersetCard t V)
      (fun T σ => k' + 1 ≤ σ.edgeCount S T)
      (((a * d).choose (k' + 1) : ℝ) * ((t : ℝ) / n) ^ (k' + 1)) (by
        intro T hT
        have hTc := (mem_powersetCard.1 hT).2
        have := prob_edge_ge hd0 S T (k' + 1)
        rwa [hSa, hTc] at this)
    rw [card_powersetCard] at h2
    exact h2

/-- Moderately large `S`: all half-edges of `S` land in `Vᶜ ∪ R` for some `R ⊆ V` of size `r`. -/
lemma prob_mid (hd : 1 ≤ d) (V : Finset (Fin n)) {p ε : ℝ} (hp0 : 0 < p) (hε : 0 ≤ ε) (a : ℕ)
    (han : a ≤ n) (hm : p * n ≤ V.card) :
    bcmProb (BadA n d V p ε a) ≤
      (n.choose a : ℝ) * ((V.card.choose ⌊p * (a - ε * n)⌋₊ : ℝ) *
        (((n : ℝ) - V.card + ⌊p * (a - ε * n)⌋₊) / n) ^ (a * d)) := by
  have hd0 : 0 < d := hd
  set r := ⌊p * (a - ε * n)⌋₊
  have hrm : r ≤ V.card := by
    have h1 : (r : ℝ) ≤ V.card := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0]; simp
      · have := Nat.floor_le (a := p * (a - ε * n)) (by
          by_contra h; push_neg at h
          have : r = 0 := Nat.floor_eq_zero.2 (by linarith)
          omega)
        have han' : (a : ℝ) ≤ n := by exact_mod_cast han
        have hpa : p * ((a : ℝ) - ε * n) ≤ p * n := by
          apply mul_le_mul_of_nonneg_left _ hp0.le
          have : 0 ≤ ε * n := by positivity
          linarith
        linarith
    exact_mod_cast h1
  have hsub : ∀ σ, BadA n d V p ε a σ →
      ∃ S ∈ powersetCard a (univ : Finset (Fin n)),
        ∃ R ∈ powersetCard r V, σ.nbhd S ∩ V ⊆ R := by
    intro σ ⟨S, hS, hbad⟩
    have hSmem : S ∈ powersetCard a (univ : Finset (Fin n)) := by
      rw [mem_powersetCard]; exact ⟨subset_univ _, hS⟩
    have hT0 : (σ.nbhd S ∩ V).card ≤ r := by
      apply Nat.le_floor; exact hbad.le
    obtain ⟨R, hR0, hRV, hRcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.inter_subset_right) hT0 hrm
    exact ⟨S, hSmem, R, mem_powersetCard.2 ⟨hRV, hRcard⟩, hR0⟩
  refine (bcmProb_mono hsub).trans ?_
  rw [← card_powersetCard_univ]
  apply union_bound
  intro S hS
  have hSa := (mem_powersetCard.1 hS).2
  have h2 := union_bound (n := n) (d := d) (powersetCard r V)
    (fun R σ => σ.nbhd S ∩ V ⊆ R)
    ((((n : ℝ) - V.card + r) / n) ^ (a * d)) (by
      intro R hR
      have hRc := (mem_powersetCard.1 hR)
      have := prob_nbhd_sub hd0 S V R hRc.1
      rwa [hSa, hRc.2] at this)
  rw [card_powersetCard] at h2
  exact h2

/-- Large `S`: some `T ⊆ V \ N(S)` of size `t` receives no edge from `S`. -/
lemma prob_large (hd : 1 ≤ d) (V : Finset (Fin n)) {p ε : ℝ} (a : ℕ) (hm : p * n ≤ V.card) :
    bcmProb (BadA n d V p ε a) ≤
      (n.choose a : ℝ) * ((V.card.choose ⌈p * ((n : ℝ) - a + ε * n)⌉₊ : ℝ) *
        (((n : ℝ) - a) / n) ^ (⌈p * ((n : ℝ) - a + ε * n)⌉₊ * d)) := by
  have hd0 : 0 < d := hd
  set t := ⌈p * ((n : ℝ) - a + ε * n)⌉₊
  have hsub : ∀ σ, BadA n d V p ε a σ →
      ∃ S ∈ powersetCard a (univ : Finset (Fin n)),
        ∃ T ∈ powersetCard t V, σ.edgeCount S T = 0 := by
    intro σ ⟨S, hS, hbad⟩
    have hSmem : S ∈ powersetCard a (univ : Finset (Fin n)) := by
      rw [mem_powersetCard]; exact ⟨subset_univ _, hS⟩
    have hsplit := Finset.card_sdiff_add_card_inter V (σ.nbhd S)
    have hT1 : t ≤ (V \ σ.nbhd S).card := by
      apply Nat.ceil_le.2
      have hc : ((V \ σ.nbhd S).card : ℝ) = V.card - ((σ.nbhd S) ∩ V).card := by
        rw [Finset.inter_comm]
        have : ((V \ σ.nbhd S).card : ℝ) + (V ∩ σ.nbhd S).card = V.card := by exact_mod_cast hsplit
        linarith
      rw [hc]
      have e : p * ((n : ℝ) - a + ε * n) = p * n - p * ((a : ℝ) - ε * n) := by ring
      linarith
    obtain ⟨T, hTT1, hTcard⟩ := Finset.exists_subset_card_eq hT1
    refine ⟨S, hSmem, T, mem_powersetCard.2 ⟨hTT1.trans Finset.sdiff_subset, hTcard⟩, ?_⟩
    apply edgeCount_eq_zero
    intro j hj
    exact (Finset.mem_sdiff.1 (hTT1 hj)).2
  refine (bcmProb_mono hsub).trans ?_
  rw [← card_powersetCard_univ]
  apply union_bound
  intro S hS
  have hSa := (mem_powersetCard.1 hS).2
  have h2 := union_bound (n := n) (d := d) (powersetCard t V)
    (fun T σ => σ.edgeCount S T = 0)
    ((((n : ℝ) - a) / n) ^ (t * d)) (by
      intro T hT
      have hTc := (mem_powersetCard.1 hT).2
      have := prob_edge_zero hd0 S T
      rwa [hSa, hTc] at this)
  rw [card_powersetCard] at h2
  exact h2

end RandRegSparse.P35


namespace RandRegSparse.P35

open Finset Real

variable {n d : ℕ}

lemma bcmProb_false : bcmProb (fun _ : BiConfig n d => False) = 0 := by
  classical
  rw [bcmProb_eq]; simp

lemma bcmProb_compl (A : BiConfig n d → Prop) : bcmProb (fun σ => ¬ A σ) = 1 - bcmProb A := by
  classical
  rw [bcmProb_eq, bcmProb_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BiConfig n d))) (p := A)
  rw [card_univ, card_biconfig] at h
  have hf : (0:ℝ) < (n * d).factorial := by exact_mod_cast Nat.factorial_pos _
  have h' : ((univ.filter A).card : ℝ) + (univ.filter (fun σ => ¬ A σ)).card = (n * d).factorial := by
    exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, h', div_self hf.ne']

lemma perA (V : Finset (Fin n)) {p ε δ L ℓ s₂ β : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp1 : p < 1) (hℓ : ℓ = log (1 / (1 - p))) (hℓ0 : 0 < ℓ)
    (hε : 0 < ε) (hL : L = log (1 / ε)) (hδ : 0 ≤ δ) (hL6 : 6 ≤ L)
    (hm : p * n ≤ V.card) (hm2 : (V.card : ℝ) < p * n + 1)
    (hdℓ : (1 + δ) * L ≤ d * ℓ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcII : δ * L / 8 ≤ (1 - β) * d * ℓ - β * d * (1 + log (1 / β)) - 1 - L)
    (hβd : 8 ≤ β * d) (hc1 : 2 + δ * L / 8 ≤ β * d * L / 32)
    (hc2 : 2 * (1 + log (1 / β)) ≤ L / 8)
    (hs20 : 0 < s₂) (hs21 : s₂ < 1) (hs2 : p * s₂ ≤ (1 - p) * ℓ / 4)
    (hd1 : 2 * (1 + 1 / p) ≤ d) (hd2 : 4 * (1 / p + 1 + log 2) ≤ d * s₂)
    (hε2 : ε * ℓ / (2 * p) ≤ exp (-(ℓ / (2 * p))) * s₂)
    (a : ℕ) (han : a ≤ n) :
    bcmProb (BadA n d V p ε a) ≤
      if (a : ℝ) ≤ ε * n then 0 else 2 * exp (-(δ * n * ε * L) / 8) := by
  have hVn : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hZ := exp_pos (-(δ * n * ε * L) / 8)
  split_ifs with haε
  · calc bcmProb (BadA n d V p ε a) ≤ bcmProb (fun _ : BiConfig n d => False) := by
          apply bcmProb_mono
          intro σ ⟨S, _, hbad⟩
          have : p * ((a : ℝ) - ε * n) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith)
          have : (0:ℝ) ≤ ((σ.nbhd S) ∩ V).card := by positivity
          linarith
      _ = 0 := bcmProb_false
  push_neg at haε
  have haε' := haε.le
  by_cases hs : p * ((a : ℝ) / n) ≤ (1 - p) * ℓ / 4
  · by_cases hΛ : L / 8 ≤ log ((n : ℝ) / a)
    · refine (prob_small hd V hp0 hε.le (β := β) a han hm).trans ?_
      have hlog : log ((n : ℝ) / a) ≤ L := hL ▸ P35R.log_div_le_L hε hn haε'
      have h1 := P35R.regII (m := V.card) hn han hd hβ0 hβ1 hε haε' hlog hm hVn hp0 hp1 hℓ hδ
        (by linarith) hcII
      have h2 := P35R.regIII (m := V.card) hn han hd hVn hβ0 hε haε' hΛ hβd hc1 hc2 hδ
        (by linarith) hp0 hp1.le
      linarith
    · push_neg at hΛ
      refine (prob_mid hd V hp0 hε.le a han hm).trans ?_
      have := P35R.regIa (m := V.card) hn han hm hVn hp0 hp1 hℓ hε haε' hΛ.le hs hdℓ
        (by linarith) hδ
      linarith
  · push_neg at hs
    refine (prob_large hd V (ε := ε) a hm).trans ?_
    have has : s₂ * n < a := by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have h1 : p * s₂ < p * ((a:ℝ) / n) := lt_of_le_of_lt hs2 hs
      have h2 : s₂ < (a:ℝ) / n := lt_of_mul_lt_mul_left h1 hp0.le
      rwa [lt_div_iff₀ hn'] at h2
    have := P35R.regIb (m := V.card) hn han hd hm hm2 hp0 hℓ0 hε hs20 hs21 has hd1 hd2 hdℓ hε2 hδ
      (by linarith)
    linarith

lemma bad_le (V : Finset (Fin n)) {p ε : ℝ} (Z : ℝ) (hZ : 0 ≤ Z) (hε : 0 ≤ ε)
    (h : ∀ a ≤ n, bcmProb (BadA n d V p ε a) ≤ if (a : ℝ) ≤ ε * n then 0 else 2 * Z) :
    bcmProb (fun σ : BiConfig n d => ∃ S : Finset (Fin n),
      (((σ.nbhd S) ∩ V).card : ℝ) < p * ((S.card : ℝ) - ε * n)) ≤ 2 * n * Z := by
  have hsub : ∀ σ : BiConfig n d, (∃ S : Finset (Fin n),
      (((σ.nbhd S) ∩ V).card : ℝ) < p * ((S.card : ℝ) - ε * n)) →
      ∃ a ∈ range (n + 1), BadA n d V p ε a σ := by
    rintro σ ⟨S, hS⟩
    refine ⟨S.card, mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ S)), S, rfl, hS⟩
  refine (bcmProb_mono hsub).trans ((bcmProb_exists_le _ _).trans ?_)
  calc ∑ a ∈ range (n + 1), bcmProb (BadA n d V p ε a)
      ≤ ∑ a ∈ range (n + 1), (if (a : ℝ) ≤ ε * n then 0 else 2 * Z) :=
        sum_le_sum (fun a ha => h a (Nat.lt_succ_iff.1 (mem_range.1 ha)))
    _ ≤ ∑ a ∈ range (n + 1), (if a = 0 then (0 : ℝ) else 2 * Z) := by
        apply sum_le_sum; intro a _
        by_cases h1 : (a : ℝ) ≤ ε * n
        · rw [if_pos h1]; split_ifs <;> linarith
        · rw [if_neg h1]
          have ha0 : a ≠ 0 := by
            rintro rfl; apply h1; simp only [Nat.cast_zero]; positivity
          rw [if_neg ha0]
    _ = 2 * n * Z := by
        rw [sum_range_succ']
        simp only [Nat.succ_ne_zero, if_false, if_true, add_zero, sum_const, card_range,
          nsmul_eq_mul]
        ring

lemma good_of_not_bad (σ : BiConfig n d) (V : Finset (Fin n)) {p ε : ℝ} (hp0 : 0 < p)
    (h : ¬ ∃ S : Finset (Fin n), (((σ.nbhd S) ∩ V).card : ℝ) < p * ((S.card : ℝ) - ε * n)) :
    (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V) := by
  classical
  have hD : ∀ j, 0 ≤ bernoulliDemand p V j := by
    intro j; unfold bernoulliDemand; split_ifs <;> positivity
  obtain ⟨S, hS⟩ := (fulfilled_min_cut σ.Adj (bernoulliDemand p V) hD).2
  push_neg at h
  have h1 := h S
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, σ.Adj i j), bernoulliDemand p V j =
      ((σ.nbhd S ∩ V).card : ℝ) / p := by
    unfold bernoulliDemand
    rw [Finset.sum_ite_mem, sum_const, nsmul_eq_mul]
    have : Finset.univ.filter (fun j => ∃ i ∈ S, σ.Adj i j) ∩ V = σ.nbhd S ∩ V := by
      ext j; simp [BiConfig.nbhd]
    rw [this]; ring
  rw [hS, hsum]
  have h2 : p * ((S.card : ℝ) - ε * n) / p ≤ ((σ.nbhd S ∩ V).card : ℝ) / p :=
    div_le_div_of_nonneg_right h1 hp0.le
  rw [mul_div_cancel_left₀ _ hp0.ne'] at h2
  linarith


/-- Choice of `β` when `δ' ≥ 1`: a fixed constant `β₀`. -/
lemma betaA {β₀ ℓ L δ' : ℝ} {d : ℕ} (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ ≤ 1 / 16)
    (hβ₀log : β₀ * (1 + log (1 / β₀)) ≤ ℓ / 16) (hℓ0 : 0 < ℓ) (hL6 : 6 ≤ L)
    (hLβ : 32 * ℓ / β₀ < L) (hLlog : 16 * (1 + log (1 / β₀)) < L) (hδ1 : 1 ≤ δ')
    (hδ'eq : (1 + δ') * L = d * ℓ) :
    0 < β₀ ∧ β₀ ≤ 1 ∧
      δ' * L / 8 ≤ (1 - β₀) * d * ℓ - β₀ * d * (1 + log (1 / β₀)) - 1 - L ∧
      8 ≤ β₀ * d ∧ 2 + δ' * L / 8 ≤ β₀ * d * L / 32 ∧ 2 * (1 + log (1 / β₀)) ≤ L / 8 := by
  have hL0 : 0 < L := by linarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have e0 : (1 + δ') * L = L + δ' * L := by ring
  have hc : 1 * L ≤ δ' * L := mul_le_mul_of_nonneg_right hδ1 hL0.le
  have hdL : L ≤ d * ℓ := by linarith
  refine ⟨hβ₀0, by linarith, ?_, ?_, ?_, by linarith⟩
  · have ha := mul_le_mul_of_nonneg_left hβ₀log hd0
    have hb := mul_le_mul_of_nonneg_right hβ₀1 (by positivity : (0:ℝ) ≤ d * ℓ)
    have e1 : (1 - β₀) * d * ℓ = d * ℓ - β₀ * (d * ℓ) := by ring
    have e2 : β₀ * d * (1 + log (1 / β₀)) = d * (β₀ * (1 + log (1 / β₀))) := by ring
    rw [e1, e2]
    linarith
  · have h1 : 32 * ℓ < β₀ * L := by
      rw [div_lt_iff₀ hβ₀0] at hLβ; linarith
    have h2 : β₀ * L ≤ β₀ * (d * ℓ) := mul_le_mul_of_nonneg_left hdL hβ₀0.le
    have h3 : 8 * ℓ ≤ β₀ * d * ℓ := by
      have e : β₀ * (d * ℓ) = β₀ * d * ℓ := by ring
      linarith
    exact le_of_mul_le_mul_right h3 hℓ0
  · have h1 : 32 * ℓ < β₀ * L := by
      rw [div_lt_iff₀ hβ₀0] at hLβ; linarith
    have h2 : 32 * ℓ * (1 + δ') ≤ β₀ * L * (1 + δ') :=
      mul_le_mul_of_nonneg_right h1.le (by linarith)
    have h3 : 32 * (1 + δ') * ℓ ≤ β₀ * d * ℓ := by
      have e : β₀ * L * (1 + δ') = β₀ * ((1 + δ') * L) := by ring
      rw [e, hδ'eq] at h2
      have e2 : 32 * ℓ * (1 + δ') = 32 * (1 + δ') * ℓ := by ring
      have e3 : β₀ * (d * ℓ) = β₀ * d * ℓ := by ring
      linarith
    have h4 : 32 * (1 + δ') ≤ β₀ * d := le_of_mul_le_mul_right h3 hℓ0
    have h5 : 32 * (1 + δ') * L ≤ β₀ * d * L := mul_le_mul_of_nonneg_right h4 hL0.le
    have e : 32 * (1 + δ') * L = 32 * L + 32 * (δ' * L) := by ring
    have hδL : 0 ≤ δ' * L := by linarith
    linarith

/-- Choice of `β = 16/d` when `δ' < 1`. -/
lemma betaB {ℓ L δ' c₁ Λ8 : ℝ} {d : ℕ} (hℓ0 : 0 < ℓ) (hL6 : 6 ≤ L)
    (hL32 : 32 * (log 32 + Λ8) < L) (hΛ8 : Λ8 = |log (8 * ℓ)|)
    (hc₁ : c₁ = 8 / 7 * (33 + 16 * ℓ + 16 * Λ8)) (hδ'L : c₁ * log L ≤ δ' * L)
    (hlogL : 1 ≤ log L) (hδ1 : δ' < 1) (hδ'eq : (1 + δ') * L = d * ℓ) (hd17 : (17 : ℝ) ≤ d) :
    0 < 16 / (d : ℝ) ∧ 16 / (d : ℝ) ≤ 1 ∧
      δ' * L / 8 ≤ (1 - 16 / (d : ℝ)) * d * ℓ - 16 / (d : ℝ) * d * (1 + log (1 / (16 / (d : ℝ))))
        - 1 - L ∧
      8 ≤ 16 / (d : ℝ) * d ∧ 2 + δ' * L / 8 ≤ 16 / (d : ℝ) * d * L / 32 ∧
      2 * (1 + log (1 / (16 / (d : ℝ)))) ≤ L / 8 := by
  have hL0 : 0 < L := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hΛ80 : 0 ≤ Λ8 := by rw [hΛ8]; exact abs_nonneg _
  have e0 : (1 + δ') * L = L + δ' * L := by ring
  have hδlt : δ' * L < 1 * L := mul_lt_mul_of_pos_right hδ1 hL0
  have hdup : d * ℓ < 2 * L := by linarith
  have hlogd : log (d / 16) ≤ log L - log (8 * ℓ) := by
    rw [← log_div hL0.ne' (by positivity)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have e : (d : ℝ) * (8 * ℓ) = 8 * (d * ℓ) := by ring
    linarith
  have hneg : -log (8 * ℓ) ≤ Λ8 := by rw [hΛ8]; exact neg_le_abs _
  have hlogL' : log L ≤ L / 32 + log 32 - 1 := by
    have := log_le_sub_one_of_pos (by positivity : (0:ℝ) < L / 32)
    rw [log_div hL0.ne' (by norm_num)] at this; linarith
  have hinv : log (1 / (16 / (d : ℝ))) = log (d / 16) := by rw [one_div_div]
  have hdd : 16 / (d : ℝ) * d = 16 := div_mul_cancel₀ _ hd0.ne'
  refine ⟨by positivity, by rw [div_le_one hd0]; linarith, ?_, by rw [hdd]; norm_num, ?_, ?_⟩
  · rw [hinv, hdd]
    have e1 : (1 - 16 / (d : ℝ)) * d * ℓ = d * ℓ - 16 * ℓ := by
      have : (1 - 16 / (d : ℝ)) * d = d - 16 := by rw [sub_mul, one_mul, hdd]
      rw [this]; ring
    rw [e1]
    have h1 : (33 + 16 * ℓ + 16 * Λ8) * log L ≤ 7 / 8 * (δ' * L) := by
      rw [hc₁] at hδ'L
      have e : 8 / 7 * (33 + 16 * ℓ + 16 * Λ8) * log L = 8 / 7 * ((33 + 16 * ℓ + 16 * Λ8) * log L) :=
        by ring
      linarith
    have h2 : 16 * log L + (17 + 16 * ℓ + 16 * Λ8) ≤ (33 + 16 * ℓ + 16 * Λ8) * log L := by
      have h0 : 0 ≤ (17 + 16 * ℓ + 16 * Λ8) * (log L - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have e : (33 + 16 * ℓ + 16 * Λ8) * log L - (16 * log L + (17 + 16 * ℓ + 16 * Λ8)) =
          (17 + 16 * ℓ + 16 * Λ8) * (log L - 1) := by ring
      linarith
    linarith
  · rw [hdd]; linarith
  · rw [hinv]; linarith

theorem prop35 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        1 - 3 * n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) <
          bcmProb (fun σ : BiConfig n d =>
            (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by
  have hq : 0 < 1 - p := by linarith
  set ℓ := log (1 / (1 - p)) with hℓ
  have hℓ0 : 0 < ℓ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  set s₂ := min ((1 - p) * ℓ / (4 * p)) (1 / 2) with hs₂
  have hs20 : 0 < s₂ := lt_min (by positivity) (by norm_num)
  have hs21 : s₂ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs2 : p * s₂ ≤ (1 - p) * ℓ / 4 := by
    have := min_le_left ((1 - p) * ℓ / (4 * p)) (1 / 2)
    calc p * s₂ ≤ p * ((1 - p) * ℓ / (4 * p)) := mul_le_mul_of_nonneg_left this hp0.le
      _ = (1 - p) * ℓ / 4 := by field_simp
  set b₀ := min (1 / 4 : ℝ) (ℓ / 48) with hb₀
  have hb₀0 : 0 < b₀ := lt_min (by norm_num) (by positivity)
  have hb₀1 : b₀ ≤ 1 / 4 := min_le_left _ _
  have hb₀2 : b₀ ≤ ℓ / 48 := min_le_right _ _
  set β₀ := b₀ ^ 2 with hβ₀
  have hβ₀0 : 0 < β₀ := by positivity
  have hβ₀1 : β₀ ≤ 1 / 16 := by
    rw [hβ₀]; have := mul_le_mul hb₀1 hb₀1 hb₀0.le (by norm_num); nlinarith
  have hβ₀log : β₀ * (1 + log (1 / β₀)) ≤ ℓ / 16 := by
    have h1 : log (1 / β₀) = 2 * log (1 / b₀) := by
      rw [hβ₀, one_div, one_div, log_inv, log_inv, log_pow]; push_cast; ring
    have h2 : log (1 / b₀) ≤ 1 / b₀ - 1 := log_le_sub_one_of_pos (by positivity)
    have h3 : β₀ * (1 + log (1 / β₀)) ≤ b₀ ^ 2 * (1 + 2 * (1 / b₀ - 1)) := by
      rw [h1, hβ₀]; apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h4 : b₀ ^ 2 * (1 + 2 * (1 / b₀ - 1)) = 2 * b₀ - b₀ ^ 2 := by field_simp; ring
    have h5 : 0 ≤ b₀ ^ 2 := by positivity
    linarith
  set Λ8 := |log (8 * ℓ)| with hΛ8
  have hΛ80 : 0 ≤ Λ8 := abs_nonneg _
  set C₀ := 1 / p + 1 + log 2 with hC₀
  set c₁ := 8 / 7 * (33 + 16 * ℓ + 16 * Λ8) with hc₁
  set L₀ := max (max (max 6 (32 * ℓ / β₀)) (max (16 * (1 + log (1 / β₀))) (17 * ℓ)))
      (max (32 * (log 32 + Λ8)) (max (2 * ℓ * (1 + 1 / p)) (4 * C₀ * ℓ / s₂))) with hL₀
  set ε₂ := 2 * p * exp (-(ℓ / (2 * p))) * s₂ / ℓ with hε₂
  refine ⟨min (exp (-L₀)) ε₂, lt_min (exp_pos _) (by positivity), c₁, by positivity, ?_⟩
  intro ε hε hεlt δ hδ n hn V hV d hd
  -- `hd` is already stated with `ℓ`
  set L := log (1 / ε) with hL
  have hLgt : L₀ < L := by
    have h1 : ε < exp (-L₀) := lt_of_lt_of_le hεlt (min_le_left _ _)
    have h2 := log_lt_log hε h1
    rw [log_exp] at h2
    rw [hL, one_div, log_inv]; linarith
  simp only [hL₀, max_lt_iff] at hLgt
  obtain ⟨⟨⟨hL6, hLβ⟩, hLlog, hL17⟩, hL32, hLp, hLC⟩ := hLgt
  have hL0 : 0 < L := by linarith
  have hε2 : ε * ℓ / (2 * p) ≤ exp (-(ℓ / (2 * p))) * s₂ := by
    have h1 : ε ≤ ε₂ := hεlt.le.trans (min_le_right _ _)
    rw [hε₂] at h1
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1 hℓ0.le
    have e : 2 * p * exp (-(ℓ / (2 * p))) * s₂ / ℓ * ℓ = exp (-(ℓ / (2 * p))) * s₂ * (2 * p) := by
      field_simp
    linarith
  -- log L ≥ 1
  have hlogL : 1 ≤ log L := by
    rw [← log_exp 1]
    apply log_le_log (exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  -- δ ≥ 0 and its consequences
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hδL : c₁ * log L ≤ δ * L := by
    rw [div_le_iff₀ hL0] at hδ; exact hδ
  have hdℓ : (1 + δ) * L ≤ d * ℓ := by
    rw [div_le_iff₀ hℓ0] at hd; exact hd
  set δ' := d * ℓ / L - 1 with hδ'
  have hδ'eq : (1 + δ') * L = d * ℓ := by rw [hδ']; field_simp; ring
  have hδδ' : δ ≤ δ' := by
    rw [hδ', le_sub_iff_add_le, le_div_iff₀ hL0]; linarith
  have hδ'0 : 0 ≤ δ' := hδ0.trans hδδ'
  have hδ'L : c₁ * log L ≤ δ' * L := hδL.trans (mul_le_mul_of_nonneg_right hδδ' hL0.le)
  have hdℓ' : (1 + δ') * L ≤ d * ℓ := hδ'eq.le
  have hdL : L ≤ d * ℓ := by
    have e : (1 + δ') * L = L + δ' * L := by ring
    have := mul_nonneg hδ'0 hL0.le
    linarith
  have hdR : (17 : ℝ) ≤ d := by
    have : 17 * ℓ ≤ d * ℓ := by linarith
    exact le_of_mul_le_mul_right this hℓ0
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith)
  have hd1' : 2 * (1 + 1 / p) ≤ d := by
    have : 2 * (1 + 1 / p) * ℓ ≤ d * ℓ := by linarith
    exact le_of_mul_le_mul_right this hℓ0
  have hd2' : 4 * (1 / p + 1 + log 2) ≤ d * s₂ := by
    have h1 : 4 * C₀ * ℓ / s₂ ≤ d * ℓ := by linarith
    rw [div_le_iff₀ hs20] at h1
    have h2 : 4 * C₀ * ℓ ≤ d * s₂ * ℓ := by linarith
    exact le_of_mul_le_mul_right h2 hℓ0
  -- reduce to `|V'| = ⌈np⌉`
  have hnp : 0 ≤ (n : ℝ) * p := by positivity
  have hceil : ⌈(n : ℝ) * p⌉₊ ≤ V.card := Nat.ceil_le.2 hV
  obtain ⟨V', hV'V, hV'card⟩ := Finset.exists_subset_card_eq hceil
  have hm : p * n ≤ V'.card := by rw [hV'card, mul_comm]; exact Nat.le_ceil _
  have hm2 : (V'.card : ℝ) < p * n + 1 := by rw [hV'card, mul_comm]; exact Nat.ceil_lt_add_one (by rw [mul_comm]; exact hnp)
  -- choice of `β`
  obtain ⟨β, hβ0, hβ1, hcII, hβd, hc1, hc2⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      δ' * L / 8 ≤ (1 - β) * d * ℓ - β * d * (1 + log (1 / β)) - 1 - L ∧
      8 ≤ β * d ∧ 2 + δ' * L / 8 ≤ β * d * L / 32 ∧ 2 * (1 + log (1 / β)) ≤ L / 8 := by
    by_cases hδ1 : 1 ≤ δ'
    · exact ⟨β₀, betaA hβ₀0 hβ₀1 hβ₀log hℓ0 hL6.le hLβ hLlog hδ1 hδ'eq⟩
    · push_neg at hδ1
      exact ⟨16 / d, betaB hℓ0 hL6.le hL32 hΛ8 hc₁ hδ'L hlogL hδ1 hδ'eq hdR⟩
  -- the main bound for `V'`
  set Z' := exp (-(δ' * n * ε * L) / 8) with hZ'
  have hbad := bad_le (d := d) V' (p := p) Z' (exp_pos _).le hε.le (fun a han =>
    perA V' hn hd1 hp0 hp1 hℓ hℓ0 hε hL hδ'0 hL6.le hm hm2 hdℓ' hβ0 hβ1 hcII hβd hc1 hc2
      hs20 hs21 hs2 hd1' hd2' hε2 a han)
  have hgood : 1 - 2 * n * Z' ≤ bcmProb (fun σ : BiConfig n d =>
      (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by
    have h1 := bcmProb_compl (n := n) (d := d) (fun σ => ∃ S : Finset (Fin n),
      (((σ.nbhd S) ∩ V').card : ℝ) < p * ((S.card : ℝ) - ε * n))
    have h2 : bcmProb (fun σ : BiConfig n d => ¬ ∃ S : Finset (Fin n),
        (((σ.nbhd S) ∩ V').card : ℝ) < p * ((S.card : ℝ) - ε * n)) ≤
        bcmProb (fun σ : BiConfig n d => (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by
      apply bcmProb_mono
      intro σ hσ
      have h3 := good_of_not_bad σ V' hp0 hσ
      refine h3.trans (L38.fulfilled_mono σ.Adj ?_ ?_)
      · intro j; unfold bernoulliDemand; split_ifs <;> positivity
      · intro j; unfold bernoulliDemand
        by_cases hj : j ∈ V'
        · rw [if_pos hj, if_pos (hV'V hj)]
        · rw [if_neg hj]; split_ifs <;> positivity
    linarith
  have hZZ : Z' ≤ exp (-(δ * n * ε * L) / 8) := by
    apply exp_le_exp.2
    have : δ * (n * ε * L) ≤ δ' * (n * ε * L) := mul_le_mul_of_nonneg_right hδδ' (by positivity)
    have e1 : δ * n * ε * L = δ * (n * ε * L) := by ring
    have e2 : δ' * n * ε * L = δ' * (n * ε * L) := by ring
    rw [e1, e2]; linarith
  have hpos : 0 < (n : ℝ) * exp (-(δ * n * ε * L) / 8) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h2 : 2 * n * Z' ≤ 2 * n * exp (-(δ * n * ε * L) / 8) :=
    mul_le_mul_of_nonneg_left hZZ (by positivity)
  have e1 : 3 * (n : ℝ) * exp (-(δ * n * ε * L) / 8) = 3 * (n * exp (-(δ * n * ε * L) / 8)) := by ring
  have e2 : 2 * (n : ℝ) * exp (-(δ * n * ε * L) / 8) = 2 * (n * exp (-(δ * n * ε * L) / 8)) := by ring
  linarith

end RandRegSparse.P35


open RandRegSparse in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        1 - 3 * n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) <
          bcmProb (fun σ : BiConfig n d =>
            (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) :=
  RandRegSparse.P35.prop35 p hp0 hp1
