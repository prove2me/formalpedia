-- Prove2me | solution 1 for PropRankAgg.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:14:57.599485+00:00
-- url     : https://prove2.me/submissions/b366539c-2026-41f3-b0cb-a1c1f5f4f8f4

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable

-- ===== Solutions/PRA/Common.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

lemma mem_laterCands {o : Ranking m} {k : ℕ} {y : Fin m} :
    y ∈ laterCands o k ↔ k ≤ (o y : ℕ) := by
  simp [laterCands]

lemma card_laterCands (o : Ranking m) (k : ℕ) : (laterCands o k).card = m - k := by
  have h1 : (laterCands o k).map o.toEmbedding = univ.filter (fun i : Fin m => k ≤ (i : ℕ)) := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, laterCands, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro h; exact ⟨o.symm i, by simpa using h, by simp⟩
  have h2 : (univ.filter (fun i : Fin m => k ≤ (i : ℕ))).map Fin.valEmbedding = Ico k m := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨j, h2⟩, h1, rfl⟩
  rw [← card_map o.toEmbedding, h1, ← card_map Fin.valEmbedding, h2, Nat.card_Ico]

lemma symm_mem_laterCands (o : Ranking m) (k : ℕ) (h : k < m) :
    o.symm ⟨k, h⟩ ∈ laterCands o k := by
  simp [laterCands]

lemma symm_not_mem_laterCands_succ (o : Ranking m) (k : ℕ) (h : k < m) :
    o.symm ⟨k, h⟩ ∉ laterCands o (k + 1) := by
  simp [laterCands]

lemma laterCands_succ (o : Ranking m) (k : ℕ) (h : k < m) :
    laterCands o k = insert (o.symm ⟨k, h⟩) (laterCands o (k + 1)) := by
  ext y
  simp only [laterCands, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro hy
    rcases Nat.eq_or_lt_of_le hy with h' | h'
    · left; apply o.injective; simp only [Equiv.apply_symm_apply]; ext; simp [h']
    · right; omega
  · rintro (rfl | hy)
    · simp
    · omega

lemma laterCands_succ_eq_erase (o : Ranking m) (k : ℕ) (h : k < m) :
    laterCands o (k + 1) = (laterCands o k).erase (o.symm ⟨k, h⟩) := by
  rw [laterCands_succ o k h, erase_insert (symm_not_mem_laterCands_succ o k h)]

lemma laterCands_zero (o : Ranking m) : laterCands o 0 = univ := by
  ext y; simp [laterCands]

/-! ### `candUtil` -/

lemma candUtil_eq_filter (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) :
    candUtil p x X = (X.filter (fun y => p x < p y)).card := by
  unfold candUtil
  congr 1
  ext y
  rw [mem_filter, mem_filter, mem_erase]
  simp only [Ranking.Prefers]
  constructor
  · rintro ⟨⟨_, hy⟩, h⟩; exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩; exact ⟨⟨fun e => by subst e; exact lt_irrefl _ h, hy⟩, h⟩

lemma candUtil_le (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) (hx : x ∈ X) :
    candUtil p x X ≤ X.card - 1 := by
  unfold candUtil
  calc ((X.erase x).filter _).card ≤ (X.erase x).card := card_filter_le _ _
    _ = X.card - 1 := card_erase_of_mem hx

lemma candUtil_lt_of_prefers (p : Ranking m) (X : Finset (Fin m)) {x y : Fin m}
    (hy : y ∈ X) (hxy : p x < p y) : candUtil p y X < candUtil p x X := by
  rw [candUtil_eq_filter, candUtil_eq_filter]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨y, ?_, ?_⟩
    · simp [hy, hxy]
    · simp
  · intro z hz
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hxy hz.2⟩

lemma candUtil_injOn (p : Ranking m) (X : Finset (Fin m)) :
    Set.InjOn (fun x => candUtil p x X) X := by
  intro x hx y hy hxy
  simp only at hxy
  by_contra hne
  have : p x ≠ p y := fun h => hne (p.injective h)
  rcases lt_or_gt_of_ne this with h | h
  · have := candUtil_lt_of_prefers p X (mem_coe.1 hy) h; omega
  · have := candUtil_lt_of_prefers p X (mem_coe.1 hx) h; omega

lemma image_candUtil (p : Ranking m) (X : Finset (Fin m)) :
    X.image (fun x => candUtil p x X) = range X.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    simp only [mem_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    have := candUtil_le p x X hx
    have : 0 < X.card := card_pos.2 ⟨x, hx⟩
    simp only [mem_range]; omega
  · rw [card_image_of_injOn (candUtil_injOn p X), card_range]

lemma exists_candUtil_eq (p : Ranking m) (X : Finset (Fin m)) (j : ℕ) (hj : j < X.card) :
    ∃ x ∈ X, candUtil p x X = j := by
  have : j ∈ X.image (fun x => candUtil p x X) := by rw [image_candUtil]; simpa using hj
  simpa using this

lemma sum_candUtil (p : Ranking m) (X : Finset (Fin m)) :
    ∑ x ∈ X, candUtil p x X = ∑ j ∈ range X.card, j := by
  rw [← image_candUtil p X, sum_image (candUtil_injOn p X)]

lemma two_mul_sum_range (n : ℕ) : 2 * ∑ j ∈ range n, j = n * (n - 1) := by
  rw [mul_comm]; exact Finset.sum_range_id_mul_two n

lemma sum_candUtil_real (p : Ranking m) (X : Finset (Fin m)) :
    ∑ x ∈ X, (candUtil p x X : ℝ) = (X.card : ℝ) * ((X.card : ℝ) - 1) / 2 := by
  have h := two_mul_sum_range X.card
  rw [← sum_candUtil p X] at h
  have h' : ((2 * ∑ x ∈ X, candUtil p x X : ℕ) : ℝ) = ((X.card * (X.card - 1) : ℕ) : ℝ) := by
    rw [h]
  push_cast at h'
  rcases Nat.eq_zero_or_pos X.card with h0 | h0
  · rw [card_eq_zero.1 h0]; simp
  · rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith

/-- Distinct naturals bounded below by `c`: `|s|(|s|-1)/2 + c|s| ≤ ∑`. -/
lemma sum_distinct_ge {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f s) (c : ℕ) (hc : ∀ y ∈ s, c ≤ f y) :
    s.card * s.card + 2 * c * s.card ≤ 2 * ∑ y ∈ s, f y + s.card := by
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs; simp
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
    set s' := s.erase a with hs'
    have hss : s' ⊂ s := erase_ssubset ha
    have hinj' : Set.InjOn f s' := hf.mono (by simp [hs'])
    have hc' : ∀ y ∈ s', f a + 1 ≤ f y := by
      intro y hy
      have hy' : y ∈ s := mem_of_mem_erase hy
      have hne : y ≠ a := ne_of_mem_erase hy
      have h1 := hmin y hy'
      have : f y ≠ f a := fun e => hne (hf (mem_coe.2 hy') (mem_coe.2 ha) e)
      omega
    have IH := ih s' hss hinj' (f a + 1) hc'
    have hcard : s.card = s'.card + 1 := (card_erase_add_one ha).symm
    have hsum : ∑ y ∈ s, f y = f a + ∑ y ∈ s', f y := (add_sum_erase s f ha).symm
    rw [hcard, hsum]
    have hca := hc a ha
    nlinarith

lemma sum_distinct_ge_real {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f s) (c : ℕ) (hc : ∀ y ∈ s, c ≤ f y) :
    (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 + c * s.card ≤ ∑ y ∈ s, (f y : ℝ) := by
  have h := sum_distinct_ge s f hf c hc
  have h' : ((s.card * s.card + 2 * c * s.card : ℕ) : ℝ) ≤ ((2 * ∑ y ∈ s, f y + s.card : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast at h'
  linarith

/-- The sum of `candUtil` over a subset `Z ⊆ X` is at least `|Z|(|Z|-1)/2`. -/
lemma sum_candUtil_subset_ge (p : Ranking m) (X Z : Finset (Fin m)) (hZ : Z ⊆ X) :
    (Z.card : ℝ) * ((Z.card : ℝ) - 1) / 2 ≤ ∑ y ∈ Z, (candUtil p y X : ℝ) := by
  have := sum_distinct_ge_real Z (fun y => candUtil p y X)
    ((candUtil_injOn p X).mono (by exact_mod_cast hZ)) 0 (fun _ _ => Nat.zero_le _)
  simpa using this

/-- If every `y ∈ Z ⊆ X` is ranked above `x` by `p`, then
`∑_{y ∈ Z} u(p,y,X) - |Z| u(p,x,X) ≥ |Z|(|Z|+1)/2`. -/
lemma sum_candUtil_above_ge (p : Ranking m) (X Z : Finset (Fin m)) (hZ : Z ⊆ X) (x : Fin m)
    (hx : x ∈ X) (habove : ∀ y ∈ Z, p y < p x) :
    (Z.card : ℝ) * ((Z.card : ℝ) + 1) / 2 ≤
      ∑ y ∈ Z, (candUtil p y X : ℝ) - Z.card * (candUtil p x X : ℝ) := by
  have hc : ∀ y ∈ Z, candUtil p x X + 1 ≤ candUtil p y X := by
    intro y hy
    have := candUtil_lt_of_prefers p X hx (habove y hy)
    omega
  have := sum_distinct_ge_real Z (fun y => candUtil p y X)
    ((candUtil_injOn p X).mono (by exact_mod_cast hZ)) (candUtil p x X + 1) hc
  push_cast at this
  nlinarith

lemma candUtil_nonneg_real (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) :
    (0 : ℝ) ≤ candUtil p x X := Nat.cast_nonneg _

/-- If every `y ∈ Z` (with `Z ⊆ X \ {x}`) is ranked above `x`, then `u(p,x,X) ≤ |X| - 1 - |Z|`. -/
lemma candUtil_le_of_above (p : Ranking m) (X Z : Finset (Fin m)) (x : Fin m) (hx : x ∈ X)
    (hZ : Z ⊆ X.erase x) (habove : ∀ y ∈ Z, p y < p x) :
    candUtil p x X + Z.card ≤ X.card - 1 := by
  unfold candUtil
  have hdisj : Disjoint ((X.erase x).filter (fun y => p.Prefers x y)) Z := by
    rw [disjoint_left]
    intro y hy hyZ
    rw [mem_filter] at hy
    simp only [Ranking.Prefers] at hy
    have := habove y hyZ
    exact absurd (lt_trans hy.2 this) (lt_irrefl _)
  have := card_union_of_disjoint hdisj
  have hsub : (X.erase x).filter (fun y => p.Prefers x y) ∪ Z ⊆ X.erase x :=
    union_subset (filter_subset _ _) hZ
  have := card_le_card hsub
  rw [card_erase_of_mem hx] at this
  omega

/-! ### Borda scores -/

lemma borda_nonneg (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m)) :
    0 ≤ borda b x X :=
  sum_nonneg fun p _ => mul_nonneg (hb p) (Nat.cast_nonneg _)

lemma sum_borda (b : Ranking m → ℝ) (X : Finset (Fin m)) :
    ∑ x ∈ X, borda b x X = (∑ p, b p) * ((X.card : ℝ) * ((X.card : ℝ) - 1) / 2) := by
  unfold borda
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_candUtil_real]

/-- A Borda winner has at least the average Borda score. -/
lemma borda_max_ge (b : Ranking m → ℝ) (X : Finset (Fin m)) (x : Fin m)
    (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (hX : X.Nonempty) :
    (∑ p, b p) * ((X.card : ℝ) - 1) / 2 ≤ borda b x X := by
  have h1 := sum_borda b X
  have h2 : ∑ y ∈ X, borda b y X ≤ ∑ y ∈ X, borda b x X := sum_le_sum hmax
  rw [sum_const, nsmul_eq_mul] at h2
  have hc : (0 : ℝ) < X.card := by exact_mod_cast card_pos.2 hX
  rw [h1] at h2
  have : (∑ p, b p) * ((X.card : ℝ) - 1) / 2 * X.card ≤ borda b x X * X.card := by
    nlinarith
  exact le_of_mul_le_mul_right this hc

/-- The Borda score of `x` is at least `b(p) · u(p, x, X)` for every single ranking. -/
lemma borda_ge_single (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (p : Ranking m) : b p * (candUtil p x X : ℝ) ≤ borda b x X := by
  unfold borda
  exact single_le_sum (f := fun q => b q * (candUtil q x X : ℝ))
    (fun q _ => mul_nonneg (hb q) (Nat.cast_nonneg _)) (mem_univ p)

/-! ### Utility decomposition -/

lemma util_eq_sum (p o : Ranking m) :
    util p o = ∑ x, candUtil p x (laterCands o (o x)) := by
  unfold util
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  unfold candUtil
  apply congrArg Finset.card
  ext y
  rw [mem_filter, mem_filter, mem_erase, mem_laterCands]
  simp only [mem_univ, true_and, Ranking.Prefers]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun e => by subst e; exact lt_irrefl _ h2, ?_⟩, h1⟩
    exact le_of_lt (by exact_mod_cast h2)
  · rintro ⟨⟨hne, hle⟩, h1⟩
    refine ⟨h1, ?_⟩
    have : o x ≠ o y := fun e => hne (o.injective e).symm
    have hle' : o x ≤ o y := by exact_mod_cast hle
    exact lt_of_le_of_ne hle' this

end PropRankAgg.PRA

-- ===== Solutions/PRA/PSB.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

lemma psb_aux_succ (R : Ranking m → ℝ) (o : Ranking m) (k : ℕ) (h : k < m) (p : Ranking m) :
    psbBudget R o (k + 1) p = psbBudget R o k p -
      min (((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
          psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k))
        (psbBudget R o k p) := by
  rw [psbBudget]; dsimp only; rw [dif_pos h]

lemma psb_aux_succ_of_ge (R : Ranking m → ℝ) (o : Ranking m) (k : ℕ) (h : m ≤ k)
    (p : Ranking m) : psbBudget R o (k + 1) p = psbBudget R o k p := by
  rw [psbBudget]; dsimp only; rw [dif_neg (by omega)]

lemma psb_aux_zero (R : Ranking m → ℝ) (o : Ranking m) (p : Ranking m) :
    psbBudget R o 0 p = R p * (m.choose 2 : ℝ) := by
  rw [psbBudget]

lemma psb_aux_total0 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∑ p, psbBudget R o 0 p = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  simp only [psb_aux_zero]
  rw [← sum_mul, hR.2, one_mul, Nat.cast_choose_two]

lemma psb_aux_n_nonneg (k : ℕ) (h : k < m) : (0 : ℝ) ≤ (m : ℝ) - ((k : ℝ) + 1) := by
  have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

lemma psb_aux_card_cast (o : Ranking m) (k : ℕ) (h : k ≤ m) :
    ((laterCands o k).card : ℝ) = (m : ℝ) - k := by
  rw [card_laterCands, Nat.cast_sub h]

theorem psb_nonneg (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∀ k p, 0 ≤ psbBudget R o k p := by
  intro k
  induction k with
  | zero => intro p; rw [psb_aux_zero]; exact mul_nonneg (hR.1 p).1 (Nat.cast_nonneg _)
  | succ k ih =>
    intro p
    by_cases h : k < m
    · rw [psb_aux_succ R o k h p]
      have := min_le_right (((m : ℝ) - ((k : ℝ) + 1)) *
        (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) * psbBudget R o k p /
          borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k)) (psbBudget R o k p)
      linarith
    · rw [psb_aux_succ_of_ge R o k (by omega) p]; exact ih p

lemma psb_aux_t_nonneg (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (k : ℕ)
    (h : k < m) (p : Ranking m) :
    0 ≤ ((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
          psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) :=
  div_nonneg (mul_nonneg (mul_nonneg (psb_aux_n_nonneg k h) (Nat.cast_nonneg _))
    (psb_nonneg R hR o k p)) (borda_nonneg _ (psb_nonneg R hR o k) _ _)

/-- The payment of round `k`. -/
lemma psb_aux_pay (R : Ranking m → ℝ) (o : Ranking m) (k : ℕ) (h : k < m) (p : Ranking m) :
    psbBudget R o k p - psbBudget R o (k + 1) p =
      min (((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
          psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k))
        (psbBudget R o k p) := by
  rw [psb_aux_succ R o k h p]; ring

theorem psb_mono (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∀ k p, psbBudget R o (k + 1) p ≤ psbBudget R o k p := by
  intro k p
  by_cases h : k < m
  · have h1 := psb_aux_pay R o k h p
    have h2 := le_min (psb_aux_t_nonneg R hR o k h p) (psb_nonneg R hR o k p)
    linarith
  · rw [psb_aux_succ_of_ge R o k (by omega) p]

lemma psb_aux_antitone (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∀ k p, psbBudget R o k p ≤ psbBudget R o 0 p := by
  intro k
  induction k with
  | zero => intro p; exact le_rfl
  | succ k ih => intro p; exact le_trans (psb_mono R hR o k p) (ih p)

/-- `(m - (k+1)) · b(p) ≤ U(b_k, x_k, X_k)`: the top candidate of `p` in `X_k`. -/
lemma psb_aux_top (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (k : ℕ) (h : k < m) (p : Ranking m) :
    ((m : ℝ) - ((k : ℝ) + 1)) * psbBudget R o k p ≤
      borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) := by
  have hc : (laterCands o k).card = m - k := card_laterCands o k
  obtain ⟨z, hz, hzu⟩ := exists_candUtil_eq p (laterCands o k) ((laterCands o k).card - 1)
    (by rw [hc]; omega)
  have h1 := borda_ge_single (psbBudget R o k) (psb_nonneg R hR o k) z (laterCands o k) p
  have h2 := ho k h z hz
  rw [hzu, hc] at h1
  have e : (((m - k - 1 : ℕ)) : ℝ) = (m : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  rw [e] at h1
  linarith

lemma psb_aux_u_le (o : Ranking m) (k : ℕ) (h : k < m) (p : Ranking m) (x : Fin m)
    (hx : x ∈ laterCands o k) :
    (candUtil p x (laterCands o k) : ℝ) ≤ (m : ℝ) - ((k : ℝ) + 1) := by
  have h1 := candUtil_le p x (laterCands o k) hx
  rw [card_laterCands] at h1
  have : ((candUtil p x (laterCands o k) : ℕ) : ℝ) ≤ ((m - k - 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

theorem psb_pay_le_util (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (k : ℕ) (h : k < m) (p : Ranking m) :
    psbBudget R o k p - psbBudget R o (k + 1) p ≤
      (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) := by
  rw [psb_aux_pay R o k h p]
  have hb := psb_nonneg R hR o k p
  have hU := borda_nonneg _ (psb_nonneg R hR o k) (o.symm ⟨k, h⟩) (laterCands o k)
  have hu : (0 : ℝ) ≤ candUtil p (o.symm ⟨k, h⟩) (laterCands o k) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · rw [← hb0]; exact le_trans (min_le_right _ _) hu
  rcases eq_or_lt_of_le hU with hU0 | hUpos
  · rw [← hU0, div_zero]; exact le_trans (min_le_left _ _) hu
  refine le_trans (min_le_left _ _) ?_
  rw [div_le_iff₀ hUpos]
  have := psb_aux_top R hR o ho k h p
  have := mul_le_mul_of_nonneg_left this hu
  nlinarith

/-- Sum of the uncapped proportional payments. -/
lemma psb_aux_sum_t (R : Ranking m → ℝ) (o : Ranking m) (k : ℕ) (h : k < m) :
    ∑ p, ((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
          psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) =
      ((m : ℝ) - ((k : ℝ) + 1)) * borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) /
        borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) := by
  rw [← sum_div]
  congr 1
  unfold borda
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

lemma psb_aux_sum_t_le (R : Ranking m → ℝ) (o : Ranking m) (k : ℕ) (h : k < m) :
    ((m : ℝ) - ((k : ℝ) + 1)) * borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) /
        borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) ≤ (m : ℝ) - ((k : ℝ) + 1) := by
  rcases eq_or_ne (borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k)) 0 with h0 | h0
  · rw [h0, div_zero]; exact psb_aux_n_nonneg k h
  · rw [mul_div_assoc, div_self h0, mul_one]

theorem psb_round_le (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∀ k < m, ∑ p, (psbBudget R o k p - psbBudget R o (k + 1) p) ≤ (m : ℝ) - (k + 1) := by
  intro k h
  simp only [psb_aux_pay R o k h]
  calc _ ≤ ∑ p, ((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
          psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) :=
        sum_le_sum fun p _ => min_le_left _ _
    _ ≤ _ := by rw [psb_aux_sum_t]; exact psb_aux_sum_t_le R o k h

lemma psb_aux_total_lb (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) :
    ∀ k ≤ m, ((m : ℝ) - k) * ((m : ℝ) - k - 1) / 2 ≤ ∑ p, psbBudget R o k p := by
  intro k
  induction k with
  | zero => intro _; rw [psb_aux_total0 R hR o]; push_cast; linarith
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := psb_round_le R hR o k (by omega)
    rw [sum_sub_distrib] at h2
    push_cast
    nlinarith

lemma psb_aux_total_exact (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) :
    ∀ k, k + 3 ≤ m → ∑ p, psbBudget R o k p = ((m : ℝ) - k) * ((m : ℝ) - k - 1) / 2 := by
  intro k
  induction k with
  | zero => intro _; rw [psb_aux_total0 R hR o]; push_cast; ring
  | succ k ih =>
    intro hk
    have h : k < m := by omega
    have hT := ih (by omega)
    have hn3 : (3 : ℝ) ≤ (m : ℝ) - ((k : ℝ) + 1) := by
      have : ((k + 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      push_cast at this; linarith
    set n : ℝ := (m : ℝ) - ((k : ℝ) + 1) with hn
    set U := borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) with hUdef
    have hUavg := borda_max_ge (psbBudget R o k) (laterCands o k) (o.symm ⟨k, h⟩) (ho k h)
      ⟨_, symm_mem_laterCands o k h⟩
    rw [psb_aux_card_cast o k h.le, hT] at hUavg
    have hU : n * n * (n + 1) / 4 ≤ U := by
      have e : ((m : ℝ) - k) = n + 1 := by rw [hn]; ring
      rw [e] at hUavg
      have e2 : (n + 1) * (n + 1 - 1) / 2 * (n + 1 - 1) / 2 = n * n * (n + 1) / 4 := by ring
      linarith
    have hUpos : 0 < U := by nlinarith
    -- payments are uncapped
    have hpay : ∀ p, psbBudget R o k p - psbBudget R o (k + 1) p =
        n * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) * psbBudget R o k p / U := by
      intro p
      rw [psb_aux_pay R o k h p]
      apply min_eq_left
      rw [div_le_iff₀ hUpos]
      have hu := psb_aux_u_le o k h p _ (symm_mem_laterCands o k h)
      have hu0 : (0 : ℝ) ≤ candUtil p (o.symm ⟨k, h⟩) (laterCands o k) := Nat.cast_nonneg _
      have hb := psb_nonneg R hR o k p
      have : n * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) ≤ U := by nlinarith
      nlinarith
    have hsum : ∑ p, (psbBudget R o k p - psbBudget R o (k + 1) p) = n := by
      simp only [hpay]
      rw [psb_aux_sum_t, mul_div_assoc, div_self hUpos.ne', mul_one]
    rw [sum_sub_distrib, hT] at hsum
    push_cast
    linarith

theorem psb_weight (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ho : IsPSBOutput R o)
    (k : ℕ) (h : k < m) (p : Ranking m) :
    (psbBudget R o k p - psbBudget R o (k + 1) p) *
        (((m - 1 - k : ℕ) : ℝ) * (((m - 1 - k : ℕ) : ℝ) + 1)) ≤
      4 * psbBudget R o k p * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) := by
  have e : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  set n : ℝ := (m : ℝ) - ((k : ℝ) + 1) with hn
  have hn0 : 0 ≤ n := psb_aux_n_nonneg k h
  have hb := psb_nonneg R hR o k p
  have hu0 : (0 : ℝ) ≤ candUtil p (o.symm ⟨k, h⟩) (laterCands o k) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hn0 with hn00 | hnpos
  · rw [← hn00]; simp only [zero_mul, mul_zero]; positivity
  have hn1 : 1 ≤ n := by
    have : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by
      have hlt : k + 1 < m := by
        by_contra hc
        have : k + 1 = m := by omega
        rw [hn] at hnpos
        have : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast this.symm
        linarith
      exact_mod_cast hlt
    push_cast at this
    have : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have : k + 2 ≤ m := by
        by_contra hc
        have : k + 1 = m := by omega
        have : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast this.symm
        linarith
      exact_mod_cast this
    push_cast at this; linarith
  set U := borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k) with hUdef
  have hUavg := borda_max_ge (psbBudget R o k) (laterCands o k) (o.symm ⟨k, h⟩) (ho k h)
    ⟨_, symm_mem_laterCands o k h⟩
  rw [psb_aux_card_cast o k h.le] at hUavg
  have hT := psb_aux_total_lb R hR o k h.le
  have e2 : ((m : ℝ) - k) = n + 1 := by rw [hn]; ring
  rw [e2] at hUavg hT
  have hU : n * n * (n + 1) / 4 ≤ U := by
    have := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ (n + 1 - 1) / 2)
    nlinarith
  have hUpos : 0 < U := by nlinarith
  rw [psb_aux_pay R o k h p]
  set u : ℝ := (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ)
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hUpos]
  have hub : 0 ≤ u * psbBudget R o k p := mul_nonneg hu0 hb
  have : n * (n * (n + 1)) ≤ 4 * U := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hub]

lemma psb_aux_last_free (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (k : ℕ)
    (h : k < m) (hk : k + 1 = m) (p : Ranking m) :
    psbBudget R o (k + 1) p = psbBudget R o k p := by
  have h1 := psb_aux_pay R o k h p
  have e : (m : ℝ) - ((k : ℝ) + 1) = 0 := by
    have : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
    linarith
  rw [e, zero_mul, zero_mul, zero_div, min_eq_left (psb_nonneg R hR o k p)] at h1
  linarith

/-- Total budget before the last two rounds is at most `3/2`. -/
lemma psb_aux_before_last (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (k : ℕ) (hk : k + 2 = m) : ∑ p, psbBudget R o k p ≤ 3 / 2 := by
  rcases k with _ | i
  · rw [psb_aux_total0 R hR o]
    have : (m : ℝ) = 2 := by exact_mod_cast hk.symm
    rw [this]; norm_num
  · have h : i < m := by omega
    have hT := psb_aux_total_exact R hR o ho i (by omega)
    have hm : (m : ℝ) = (i : ℝ) + 3 := by exact_mod_cast (by omega : m = i + 3)
    rw [hm] at hT
    have hT3 : ∑ p, psbBudget R o i p = 3 := by rw [hT]; ring
    have hn : (m : ℝ) - ((i : ℝ) + 1) = 2 := by rw [hm]; ring
    set U := borda (psbBudget R o i) (o.symm ⟨i, h⟩) (laterCands o i) with hUdef
    have hUavg := borda_max_ge (psbBudget R o i) (laterCands o i) (o.symm ⟨i, h⟩) (ho i h)
      ⟨_, symm_mem_laterCands o i h⟩
    rw [psb_aux_card_cast o i h.le, hT3, hm] at hUavg
    have hU3 : 3 ≤ U := by linarith
    have hUpos : 0 < U := by linarith
    have hpay : ∀ p, 3 / 4 * (2 * (candUtil p (o.symm ⟨i, h⟩) (laterCands o i) : ℝ) *
        psbBudget R o i p / U) ≤ psbBudget R o i p - psbBudget R o (i + 1) p := by
      intro p
      rw [psb_aux_pay R o i h p, hn]
      have hu := psb_aux_u_le o i h p _ (symm_mem_laterCands o i h)
      rw [hn] at hu
      have hu0 : (0 : ℝ) ≤ candUtil p (o.symm ⟨i, h⟩) (laterCands o i) := Nat.cast_nonneg _
      have hb := psb_nonneg R hR o i p
      have ht0 : 0 ≤ 2 * (candUtil p (o.symm ⟨i, h⟩) (laterCands o i) : ℝ) *
          psbBudget R o i p / U := by positivity
      apply le_min
      · linarith
      · rw [mul_div_assoc', div_le_iff₀ hUpos]; nlinarith
    have hsum := sum_le_sum fun p (_ : p ∈ univ) => hpay p
    rw [← mul_sum] at hsum
    have hst := psb_aux_sum_t R o i h
    rw [hn, mul_div_assoc, div_self hUpos.ne', mul_one] at hst
    rw [hst, sum_sub_distrib, hT3] at hsum
    linarith

lemma psb_aux_last_round (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (k : ℕ) (h : k < m) (hk : k + 2 = m)
    (hB : ∑ p, psbBudget R o k p ≤ 3 / 2) : ∑ p, psbBudget R o (k + 1) p ≤ 3 / 4 := by
  have h1 : k + 1 < m := by omega
  set x := o.symm ⟨k, h⟩ with hx
  set y := o.symm ⟨k + 1, h1⟩ with hy
  set X := laterCands o k with hX
  have hxX : x ∈ X := symm_mem_laterCands o k h
  have hyX : y ∈ X := by rw [hX, mem_laterCands, hy]; simp
  have hxy : x ≠ y := by
    intro e
    have := congrArg o e
    simp [hx, hy] at this
  have hXc : X.card = 2 := by rw [hX, card_laterCands]; omega
  have hXeq : X = {x, y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · rw [hXc, card_pair hxy]
  have hn : (m : ℝ) - ((k : ℝ) + 1) = 1 := by
    have : (m : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hk.symm
    linarith
  have hsum1 : ∀ p : Ranking m, (candUtil p x X : ℝ) + (candUtil p y X : ℝ) = 1 := by
    intro p
    have := sum_candUtil_real p X
    rw [hXc] at this
    conv at this => lhs; rw [hXeq]
    rw [sum_pair hxy] at this
    rw [← hXeq] at this
    norm_num at this
    linarith
  have hule : ∀ p : Ranking m, candUtil p x X = 0 ∨ candUtil p x X = 1 := by
    intro p
    have := candUtil_le p x X hxX
    rw [hXc] at this
    omega
  set B := ∑ p, psbBudget R o k p with hBdef
  set U := borda (psbBudget R o k) x X with hUdef
  have hUy : borda (psbBudget R o k) y X ≤ U := ho k h y hyX
  have hUB : U + borda (psbBudget R o k) y X = B := by
    rw [hUdef]; unfold borda
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_add, hsum1, mul_one]
  have hU0 : 0 ≤ U := borda_nonneg _ (psb_nonneg R hR o k) x X
  have hpay : ∀ p, psbBudget R o k p - psbBudget R o (k + 1) p =
      min ((candUtil p x X : ℝ) * psbBudget R o k p / U) (psbBudget R o k p) := by
    intro p; rw [psb_aux_pay R o k h p, hn, one_mul]
  have hrem : ∑ p, psbBudget R o (k + 1) p =
      B - ∑ p, (psbBudget R o k p - psbBudget R o (k + 1) p) := by
    rw [sum_sub_distrib]; ring
  rw [hrem]
  have hpay0 : ∀ p, 0 ≤ psbBudget R o k p - psbBudget R o (k + 1) p := fun p => by
    have := psb_mono R hR o k p; linarith
  rcases eq_or_lt_of_le hU0 with hU00 | hUpos
  · have : B ≤ 0 := by linarith
    have := sum_nonneg fun p (_ : p ∈ univ) => hpay0 p
    linarith
  by_cases hU1 : 1 ≤ U
  · have : ∑ p, (psbBudget R o k p - psbBudget R o (k + 1) p) = 1 := by
      have e : ∀ p, psbBudget R o k p - psbBudget R o (k + 1) p =
          (candUtil p x X : ℝ) * psbBudget R o k p / U := by
        intro p
        rw [hpay p]
        apply min_eq_left
        rw [div_le_iff₀ hUpos]
        have hb := psb_nonneg R hR o k p
        rcases hule p with h0 | h0 <;> rw [h0] <;> push_cast <;> nlinarith
      simp only [e]
      rw [← sum_div]
      have : ∑ p, (candUtil p x X : ℝ) * psbBudget R o k p = U := by
        rw [hUdef]; unfold borda; exact sum_congr rfl fun p _ => mul_comm _ _
      rw [this, div_self hUpos.ne']
    linarith
  · push Not at hU1
    have hge : ∀ p, (candUtil p x X : ℝ) * psbBudget R o k p ≤
        psbBudget R o k p - psbBudget R o (k + 1) p := by
      intro p
      rw [hpay p]
      have hb := psb_nonneg R hR o k p
      rcases hule p with h0 | h0
      · rw [h0]; simp only [CharP.cast_eq_zero, zero_mul, zero_div]; exact le_min le_rfl hb
      · rw [h0]; simp only [Nat.cast_one, one_mul]
        apply le_min _ le_rfl
        rw [le_div_iff₀ hUpos]; nlinarith
    have hs := sum_le_sum fun p (_ : p ∈ univ) => hge p
    have : ∑ p, (candUtil p x X : ℝ) * psbBudget R o k p = U := by
      rw [hUdef]; unfold borda; exact sum_congr rfl fun p _ => mul_comm _ _
    rw [this] at hs
    linarith

theorem psb_rem (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ho : IsPSBOutput R o) :
    ∑ p, psbBudget R o m p ≤ 3 / 4 := by
  by_cases hm : m ≤ 1
  · have hC : (m.choose 2 : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have : ∀ p, psbBudget R o m p ≤ 0 := by
      intro p
      have := psb_aux_antitone R hR o m p
      rw [psb_aux_zero, hC, mul_zero] at this
      exact this
    have := sum_le_sum fun p (_ : p ∈ univ) => this p
    simp only [sum_const_zero] at this
    linarith
  · have hA := psb_aux_before_last R hR o ho (m - 2) (by omega)
    have hB := psb_aux_last_round R hR o ho (m - 2) (by omega) (by omega) hA
    have e1 : m - 2 + 1 = m - 1 := by omega
    rw [e1] at hB
    have hlast : ∀ p, psbBudget R o m p = psbBudget R o (m - 1) p := by
      intro p
      have := psb_aux_last_free R hR o (m - 1) (by omega) (by omega) p
      rwa [show m - 1 + 1 = m by omega] at this
    simp only [hlast]
    exact hB

theorem psb_rank_priceable (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) : RankPriceable R o := by
  refine ⟨fun p x => psbBudget R o (o x : ℕ) p - psbBudget R o ((o x : ℕ) + 1) p,
    ?_, ?_, ?_, ?_⟩
  · intro p x
    refine ⟨by have := psb_mono R hR o (o x : ℕ) p; simp only; linarith, ?_⟩
    have := psb_pay_le_util R hR o ho (o x : ℕ) (o x).isLt p
    simpa using this
  · -- telescoping per ranking
    have htel : ∀ p, ∑ x, (psbBudget R o (o x : ℕ) p - psbBudget R o ((o x : ℕ) + 1) p) =
        psbBudget R o 0 p - psbBudget R o m p := by
      intro p
      rw [Equiv.sum_comp o (fun i : Fin m => psbBudget R o (i : ℕ) p -
        psbBudget R o ((i : ℕ) + 1) p)]
      rw [Fin.sum_univ_eq_sum_range (fun i => psbBudget R o i p - psbBudget R o (i + 1) p) m]
      exact sum_range_sub' _ _
    intro p
    simp only
    rw [htel p, psb_aux_zero]
    have := psb_nonneg R hR o m p
    linarith [mul_comm (R p) (m.choose 2 : ℝ)]
  · intro x
    have := psb_round_le R hR o (o x : ℕ) (o x).isLt
    simpa using this
  · have htel : ∀ p, ∑ x, (psbBudget R o (o x : ℕ) p - psbBudget R o ((o x : ℕ) + 1) p) =
        psbBudget R o 0 p - psbBudget R o m p := by
      intro p
      rw [Equiv.sum_comp o (fun i : Fin m => psbBudget R o (i : ℕ) p -
        psbBudget R o ((i : ℕ) + 1) p)]
      rw [Fin.sum_univ_eq_sum_range (fun i => psbBudget R o i p - psbBudget R o (i + 1) p) m]
      exact sum_range_sub' _ _
    simp only [htel]
    rw [sum_sub_distrib]
    have h0 : ∑ p, psbBudget R o 0 p = (m.choose 2 : ℝ) := by
      simp only [psb_aux_zero]; rw [← sum_mul, hR.2, one_mul]
    rw [h0]
    have := psb_rem R hR o ho
    linarith

end PropRankAgg.PRA

-- ===== Solutions/PRA/AvgUtil.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

lemma avg_aux_sum_succ (m : ℕ) : ∑ k ∈ range m, ((k : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma avg_aux_sum_bound (m : ℕ) : ∑ k ∈ range m, ((m : ℝ) - (k + 1)) = (m : ℝ) * (m - 1) / 2 := by
  rw [sum_sub_distrib, avg_aux_sum_succ]; simp; ring

/-- Weighted payment inequality: payments `g k ∈ [0, m-(k+1)]` in rounds `k < m`, weighted by
`W (m-1-k)`, dominate `G (G + 3/4)` with `G = ∑ g`. -/
theorem weighted_payment_ineq (W : ℕ → ℝ) (hW3 : ∀ n : ℕ, 3 ≤ n → (n : ℝ) * (n + 1) ≤ W n)
    (hW12 : ∀ a1 a2 : ℝ, 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 2 →
      (a1 + a2) * (a1 + a2 + 3 / 4) ≤ a1 * W 1 + a2 * W 2)
    (m : ℕ) (g : ℕ → ℝ) (hg : ∀ k < m, 0 ≤ g k ∧ g k ≤ (m : ℝ) - (k + 1)) :
    (∑ k ∈ range m, g k) * ((∑ k ∈ range m, g k) + 3 / 4) ≤
      ∑ k ∈ range m, g k * W (m - 1 - k) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    by_cases hm : m + 1 ≤ 3
    · have hg0 := hg 0 (by omega)
      have hm2 : m ≤ 2 := by omega
      interval_cases m
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have : g 0 = 0 := by push_cast at hg0; linarith [hg0.1, hg0.2]
        simp [this]
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have hg1 := hg 1 (by omega)
        push_cast at hg0 hg1
        have : g 1 = 0 := by linarith [hg1.1, hg1.2]
        have := hW12 (g 0) 0 hg0.1 (by linarith [hg0.2]) le_rfl (by norm_num)
        simp only [show (2 - 1 - 0 : ℕ) = 1 by rfl, show (2 - 1 - 1 : ℕ) = 0 by rfl]
        rw [‹g 1 = 0›]; simp only [add_zero, zero_mul] at this ⊢; linarith
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have hg1 := hg 1 (by omega)
        have hg2 := hg 2 (by omega)
        push_cast at hg0 hg1 hg2
        have h2 : g 2 = 0 := by linarith [hg2.1, hg2.2]
        have := hW12 (g 1) (g 0) hg1.1 (by linarith [hg1.2]) hg0.1 (by linarith [hg0.2])
        simp only [show (3 - 1 - 0 : ℕ) = 2 by rfl, show (3 - 1 - 1 : ℕ) = 1 by rfl,
          show (3 - 1 - 2 : ℕ) = 0 by rfl]
        rw [h2]; nlinarith
    · push Not at hm
      have hg' : ∀ k < m, 0 ≤ g (k + 1) ∧ g (k + 1) ≤ (m : ℝ) - (k + 1) := by
        intro k hk
        have := hg (k + 1) (by omega)
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      have IH := ih (fun k => g (k + 1)) hg'
      rw [sum_range_succ', sum_range_succ']
      have hre : ∑ k ∈ range m, g (k + 1) * W (m + 1 - 1 - (k + 1)) =
          ∑ k ∈ range m, g (k + 1) * W (m - 1 - k) := by
        refine sum_congr rfl fun k hk => ?_
        congr 2; omega
      rw [hre]
      simp only [show m + 1 - 1 - 0 = m by omega]
      set A := ∑ k ∈ range m, g (k + 1) with hA
      set S' := ∑ k ∈ range m, g (k + 1) * W (m - 1 - k)
      have hAle : A ≤ (m : ℝ) * (m - 1) / 2 := by
        rw [← avg_aux_sum_bound]; exact sum_le_sum fun k hk => (hg' k (mem_range.1 hk)).2
      have ha := hg 0 (by omega)
      push_cast at ha
      have hWm := hW3 m (by omega)
      have hm1 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      have hkey : 2 * A + g 0 + 3 / 4 ≤ W m := by nlinarith [ha.2]
      nlinarith [ha.1]

/-- Abstract form of Theorems 4.6 / 5.6: any budget process with these properties guarantees
the average-utility bound to every subprofile. -/
theorem avg_util_of_payments {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (b : ℕ → Ranking m → ℝ) (W : ℕ → ℝ)
    (hW3 : ∀ n : ℕ, 3 ≤ n → (n : ℝ) * (n + 1) ≤ W n)
    (hW12 : ∀ a1 a2 : ℝ, 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 2 →
      (a1 + a2) * (a1 + a2 + 3 / 4) ≤ a1 * W 1 + a2 * W 2)
    (h0 : ∀ p, b 0 p = R p * (m.choose 2 : ℝ))
    (hnn : ∀ k ≤ m, ∀ p, 0 ≤ b k p)
    (hmono : ∀ k < m, ∀ p, b (k + 1) p ≤ b k p)
    (hround : ∀ k < m, ∑ p, (b k p - b (k + 1) p) ≤ (m : ℝ) - (k + 1))
    (hrem : ∑ p, b m p ≤ 3 / 4)
    (hW : ∀ k (h : k < m), ∀ p, (b k p - b (k + 1) p) * W (m - 1 - k) ≤
      4 * b k p * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ))
    (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by
  classical
  set C : ℝ := (m.choose 2 : ℝ) with hCdef
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  -- per-round utilities as a function on ℕ
  let U : ℕ → Ranking m → ℝ := fun k p =>
    if h : k < m then (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) else 0
  have hU0 : ∀ k p, 0 ≤ U k p := by
    intro k p; simp only [U]; split_ifs <;> positivity
  have hutil : ∀ p, (util p o : ℝ) = ∑ k ∈ range m, U k p := by
    intro p
    rw [util_eq_sum]; push_cast
    rw [← Equiv.sum_comp o.symm]
    simp only [Equiv.apply_symm_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun k => U k p) m]
    refine sum_congr rfl fun i _ => ?_
    simp only [U, dif_pos i.2, Fin.eta]
  -- theta
  let θ : Ranking m → ℝ := fun p => S p / R p
  have hθ : ∀ p, 0 ≤ θ p ∧ θ p ≤ 1 ∧ S p = θ p * R p := by
    intro p
    obtain ⟨hS0, hSR⟩ := hS p
    rcases (hR.1 p).1.eq_or_lt with h | h
    · have : S p = 0 := le_antisymm (h ▸ hSR) hS0
      simp [θ, ← h, this]
    · refine ⟨div_nonneg hS0 h.le, (div_le_one h).2 hSR, ?_⟩
      simp only [θ]; field_simp
  -- monotone budgets
  have hle0 : ∀ k ≤ m, ∀ p, b k p ≤ b 0 p := by
    intro k
    induction k with
    | zero => intro _ p; exact le_rfl
    | succ k ih => intro hk p; exact (hmono k (by omega) p).trans (ih (by omega) p)
  let g : ℕ → ℝ := fun k => ∑ p, θ p * (b k p - b (k + 1) p)
  have hg : ∀ k < m, 0 ≤ g k ∧ g k ≤ (m : ℝ) - (k + 1) := by
    intro k hk
    constructor
    · exact sum_nonneg fun p _ => mul_nonneg (hθ p).1 (by linarith [hmono k hk p])
    · refine le_trans ?_ (hround k hk)
      refine sum_le_sum fun p _ => ?_
      have := hmono k hk p
      have h1 := (hθ p).2.1
      nlinarith [(hθ p).1]
  have hineq := weighted_payment_ineq W hW3 hW12 m g hg
  -- total payment
  set G := ∑ k ∈ range m, g k with hGdef
  have hG : G = ∑ p, θ p * (b 0 p - b m p) := by
    rw [hGdef]; simp only [g]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, sum_range_sub']
  have hG0 : 0 ≤ G := sum_nonneg fun k hk => (hg k (mem_range.1 hk)).1
  have hsizeS : size S = ∑ p, θ p * R p := by
    unfold size; exact sum_congr rfl fun p _ => (hθ p).2.2
  have hGlow : C * size S - 3 / 4 ≤ G := by
    rw [hG]
    have h1 : ∑ p, θ p * (b 0 p - b m p) = C * size S - ∑ p, θ p * b m p := by
      rw [hsizeS, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [h0]; ring
    have h2 : ∑ p, θ p * b m p ≤ ∑ p, b m p := by
      refine sum_le_sum fun p _ => ?_
      have := hnn m le_rfl p
      nlinarith [(hθ p).2.1, (hθ p).1]
    linarith
  -- weighted sum bound
  have hW' : ∑ k ∈ range m, g k * W (m - 1 - k) ≤ 4 * C * ∑ p, S p * (util p o : ℝ) := by
    calc ∑ k ∈ range m, g k * W (m - 1 - k)
        = ∑ k ∈ range m, ∑ p, θ p * ((b k p - b (k + 1) p) * W (m - 1 - k)) := by
          refine sum_congr rfl fun k _ => ?_
          simp only [g]; rw [sum_mul]
          exact sum_congr rfl fun p _ => by ring
      _ ≤ ∑ k ∈ range m, ∑ p, θ p * (4 * b 0 p * U k p) := by
          refine sum_le_sum fun k hk => sum_le_sum fun p _ => ?_
          have hk' := mem_range.1 hk
          refine mul_le_mul_of_nonneg_left ?_ (hθ p).1
          have h1 := hW k hk' p
          have h2 : U k p = (candUtil p (o.symm ⟨k, hk'⟩) (laterCands o k) : ℝ) := by
            simp only [U, dif_pos hk']
          rw [h2]
          have h3 := hle0 k hk'.le p
          have h4 : (0 : ℝ) ≤ candUtil p (o.symm ⟨k, hk'⟩) (laterCands o k) := Nat.cast_nonneg _
          nlinarith
      _ = 4 * C * ∑ p, S p * (util p o : ℝ) := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [hutil p, (hθ p).2.2, h0, mul_sum, mul_sum]
          exact sum_congr rfl fun k _ => by ring
  have hmain : G * (G + 3 / 4) ≤ 4 * C * ∑ p, S p * (util p o : ℝ) := hineq.trans hW'
  have hX : 0 ≤ ∑ p, S p * (util p o : ℝ) :=
    sum_nonneg fun p _ => mul_nonneg (hS p).1 (Nat.cast_nonneg _)
  have hS0 : 0 ≤ size S := sum_nonneg fun p _ => (hS p).1
  set X := ∑ p, S p * (util p o : ℝ)
  set T := C * size S with hT
  by_cases hTs : T ≤ 3 / 4
  · have : size S * (C * size S / 4 - 3 / 16) = size S * (T - 3 / 4) / 4 := by rw [hT]; ring
    rw [this]
    have : size S * (T - 3 / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS0 (by linarith)
    linarith
  · push Not at hTs
    have hCpos : 0 < C := by
      rcases hC0.eq_or_lt with h | h
      · rw [hT, ← h] at hTs; norm_num at hTs
      · exact h
    have hGT : T - 3 / 4 ≤ G := hGlow
    have h1 : (T - 3 / 4) * T ≤ G * (G + 3 / 4) := by nlinarith
    have h2 : C * (size S * (C * size S - 3 / 4)) ≤ C * (4 * X) := by
      have : C * (size S * (C * size S - 3 / 4)) = (T - 3 / 4) * T := by rw [hT]; ring
      rw [this]; linarith
    have h3 := le_of_mul_le_mul_left h2 hCpos
    linarith

end PropRankAgg.PRA

-- ===== Solutions/Sol_thm46_main.lean =====

open ManipPotential PropRankAgg

theorem solution {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by
  refine PRA.avg_util_of_payments R hR o (psbBudget R o) (fun n => (n : ℝ) * ((n : ℝ) + 1))
    (fun n _ => le_refl _) ?_ (fun p => rfl) (fun k _ p => PRA.psb_nonneg R hR o k p)
    (fun k _ p => PRA.psb_mono R hR o k p) (PRA.psb_round_le R hR o) (PRA.psb_rem R hR o ho)
    (fun k h p => PRA.psb_weight R hR o ho k h p) S hS
  intro a1 a2 h1 h1' h2 h2'
  norm_num
  nlinarith [mul_nonneg h1 h2, mul_nonneg (sub_nonneg.2 h1') h2, mul_nonneg (sub_nonneg.2 h2') h2,
    mul_nonneg (sub_nonneg.2 h1') h1]
