-- Prove2me | solution 1 for ConsModCount.minimal_domain_matrix_lemma
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:15:43.512404+00:00
-- url     : https://prove2.me/submissions/90dc6bc7-4b32-4e19-b39a-b0a9b6b4a153

import Definitions.hex_aa.hex_80.Def_ConsModCount_Balance

set_option autoImplicit false

open ConsModCount

namespace P2M_edca89ec

open Finset

lemma rect_prop {X : Fin 2 → Fin 2 → ℝ} (h : RectangularSupport X) :
    ∀ a a' b b', 0 < X a b → 0 < X a b' → 0 < X a' b → 0 < X a' b' := by
  obtain ⟨s, A, B, -, -, hAd, hBd, hiff⟩ := h
  intro a a' b b' h1 h2 h3
  obtain ⟨i, hai, hbi⟩ := (hiff a b).mp h1
  obtain ⟨i', hai', hbi'⟩ := (hiff a b').mp h2
  obtain ⟨i'', hai'', hbi''⟩ := (hiff a' b).mp h3
  have e1 : i' = i := by
    by_contra hne; exact Set.disjoint_left.mp (hAd hne) hai' hai
  have e2 : i'' = i := by
    by_contra hne; exact Set.disjoint_left.mp (hBd hne) hbi'' hbi
  rw [e1] at hbi'; rw [e2] at hai''
  exact (hiff a' b').mpr ⟨i, hai'', hbi'⟩

lemma bro_prop {X : Fin 2 → Fin 2 → ℝ} (h : BlockRankOne X) (hpos : ∀ a b, 0 < X a b) :
    X 0 0 * X 1 1 = X 0 1 * X 1 0 := by
  obtain ⟨s, A, B, -, -, hAd, hBd, hiff, hmin⟩ := h
  obtain ⟨i, h0A, h0B⟩ := (hiff 0 0).mp (hpos 0 0)
  obtain ⟨i', h0A', h1B'⟩ := (hiff 0 1).mp (hpos 0 1)
  obtain ⟨i'', h1A'', h0B''⟩ := (hiff 1 0).mp (hpos 1 0)
  have e1 : i' = i := by
    by_contra hne; exact Set.disjoint_left.mp (hAd hne) h0A' h0A
  have e2 : i'' = i := by
    by_contra hne; exact Set.disjoint_left.mp (hBd hne) h0B'' h0B
  rw [e1] at h1B'; rw [e2] at h1A''
  exact hmin i 0 h0A 1 h1A'' 0 h0B 1 h1B'

lemma fin2_cases {a a' : Fin 2} (h : a ≠ a') (p : Fin 2) : p = a ∨ p = a' := by
  fin_cases p <;> fin_cases a <;> fin_cases a' <;> simp_all

lemma notbro_prop {X : Fin 2 → Fin 2 → ℝ} (hr : RectangularSupport X) (h : ¬ BlockRankOne X) :
    (∀ a b, 0 < X a b) ∧ X 0 0 * X 1 1 ≠ X 0 1 * X 1 0 := by
  by_contra hc
  apply h
  obtain ⟨s, A, B, hA, hB, hAd, hBd, hiff⟩ := hr
  refine ⟨s, A, B, hA, hB, hAd, hBd, hiff, ?_⟩
  intro i a ha a' ha' b hb b' hb'
  by_cases haa : a = a'
  · subst haa; ring
  by_cases hbb : b = b'
  · subst hbb; ring
  have hall : ∀ p q, 0 < X p q := by
    intro p q
    apply (hiff p q).mpr
    refine ⟨i, ?_, ?_⟩
    · rcases fin2_cases haa p with rfl | rfl <;> assumption
    · rcases fin2_cases hbb q with rfl | rfl <;> assumption
  have hD : X 0 0 * X 1 1 = X 0 1 * X 1 0 := by
    by_contra hne; exact hc ⟨hall, hne⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp_all <;>
    linarith [mul_comm (X 0 0) (X 1 1), mul_comm (X 0 1) (X 1 0)]

/-- The clean entrywise package of hypotheses. -/
structure Good {k : ℕ} (M : Fin k → Fin 2 → Fin 2 → ℝ) : Prop where
  nn : ∀ i a b, 0 ≤ M i a b
  nz : ∀ i, ∃ a b, 0 < M i a b
  k3 : 3 ≤ k
  rect : ∀ (S : Finset (Fin k)) (a a' b b' : Fin 2), 0 < ∑ i ∈ S, M i a b →
    0 < ∑ i ∈ S, M i a b' → 0 < ∑ i ∈ S, M i a' b → 0 < ∑ i ∈ S, M i a' b'
  bro : ∀ S : Finset (Fin k), S ≠ Finset.univ → (∀ a b, 0 < ∑ i ∈ S, M i a b) →
    (∑ i ∈ S, M i 0 0) * (∑ i ∈ S, M i 1 1) = (∑ i ∈ S, M i 0 1) * (∑ i ∈ S, M i 1 0)
  fpos : ∀ a b, 0 < ∑ i, M i a b
  fdet : (∑ i, M i 0 0) * (∑ i, M i 1 1) ≠ (∑ i, M i 0 1) * (∑ i, M i 1 0)

lemma good_of {k : ℕ} (M : Fin k → Fin 2 → Fin 2 → ℝ)
    (hnn : ∀ i a b, 0 ≤ M i a b) (hnz : ∀ i, M i ≠ 0) (hk : 3 ≤ k)
    (hrect : ∀ S : Finset (Fin k), RectangularSupport (fun a b => ∑ i ∈ S, M i a b))
    (hproper : ∀ S : Finset (Fin k), S ≠ Finset.univ →
      BlockRankOne (fun a b => ∑ i ∈ S, M i a b))
    (hfull : ¬ BlockRankOne (fun a b => ∑ i, M i a b)) : Good M := by
  have hf := notbro_prop (hrect Finset.univ) hfull
  refine ⟨hnn, ?_, hk, ?_, ?_, hf.1, hf.2⟩
  · intro i
    by_contra hc
    push Not at hc
    apply hnz i
    funext a b
    exact le_antisymm (hc a b) (hnn i a b)
  · intro S a a' b b'
    exact rect_prop (hrect S) a a' b b'
  · intro S hS hpos
    exact bro_prop (hproper S hS) hpos

/-- the swap of `Fin 2` -/
def sw : Fin 2 → Fin 2 := fun a => if a = 0 then 1 else 0

@[simp] lemma sw0 : sw 0 = 1 := rfl
@[simp] lemma sw1 : sw 1 = 0 := rfl
@[simp] lemma sw_sw (a : Fin 2) : sw (sw a) = a := by fin_cases a <;> rfl

lemma good_rowSwap {k : ℕ} {M : Fin k → Fin 2 → Fin 2 → ℝ} (hG : Good M) :
    Good (fun i a b => M i (sw a) b) := by
  refine ⟨fun i a b => hG.nn i _ b, ?_, hG.k3, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, b, h⟩ := hG.nz i
    exact ⟨sw a, b, by simpa using h⟩
  · intro S a a' b b'
    exact hG.rect S (sw a) (sw a') b b'
  · intro S hS hpos
    have := hG.bro S hS (fun a b => by simpa using hpos (sw a) b)
    simp only [sw0, sw1]
    linear_combination -this
  · intro a b
    exact hG.fpos (sw a) b
  · intro h
    apply hG.fdet
    simp only [sw0, sw1] at h
    linear_combination -h

lemma good_transpose {k : ℕ} {M : Fin k → Fin 2 → Fin 2 → ℝ} (hG : Good M) :
    Good (fun i a b => M i b a) := by
  refine ⟨fun i a b => hG.nn i b a, ?_, hG.k3, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, b, h⟩ := hG.nz i
    exact ⟨b, a, h⟩
  · intro S a a' b b' h1 h2 h3
    exact hG.rect S b b' a a' h1 h3 h2
  · intro S hS hpos
    have := hG.bro S hS (fun a b => hpos b a)
    linear_combination this
  · intro a b
    exact hG.fpos b a
  · intro h
    apply hG.fdet
    linear_combination h

lemma good_colSwap {k : ℕ} {M : Fin k → Fin 2 → Fin 2 → ℝ} (hG : Good M) :
    Good (fun i a b => M i a (sw b)) :=
  good_transpose (good_rowSwap (good_transpose hG))

lemma good_bothSwap {k : ℕ} {M : Fin k → Fin 2 → Fin 2 → ℝ} (hG : Good M) :
    Good (fun i a b => M i (sw a) (sw b)) :=
  good_colSwap (good_rowSwap hG)

section helpers
variable {k : ℕ} {M : Fin k → Fin 2 → Fin 2 → ℝ}

lemma ne_univ_of_notMem {S : Finset (Fin k)} {x : Fin k} (hx : x ∉ S) : S ≠ univ :=
  fun h => hx (h ▸ mem_univ x)

lemma exists_ne2 (hk : 3 ≤ k) (i j : Fin k) : ∃ l, l ≠ i ∧ l ≠ j := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin k)) ⊆ {i, j} := by
    intro l _
    by_cases hl : l = i
    · simp [hl]
    · simp [h l hl]
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : ({i, j} : Finset (Fin k)).card ≤ 2 := card_le_two
  omega

lemma exists_ne1 (hk : 3 ≤ k) (i : Fin k) : ∃ j, j ≠ i := by
  obtain ⟨l, hl, -⟩ := exists_ne2 hk i i
  exact ⟨l, hl⟩

lemma exists_ne3 (hk : 4 ≤ k) (i j l : Fin k) : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ l := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin k)) ⊆ {i, j, l} := by
    intro m _
    by_cases hm : m = i
    · simp [hm]
    by_cases hm' : m = j
    · simp [hm']
    · simp [h m hm hm']
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : ({i, j, l} : Finset (Fin k)).card ≤ 3 := card_le_three
  omega

lemma univ_eq_three (hk : k = 3) {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (univ : Finset (Fin k)) = {i, j, l} := by
  symm
  apply Finset.eq_univ_of_card
  rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl, Fintype.card_fin, hk]

lemma pos_of_ne {x : ℝ} (h0 : 0 ≤ x) (h : x ≠ 0) : 0 < x := lt_of_le_of_ne h0 (Ne.symm h)

lemma eq_zero_of_not_pos {x : ℝ} (h0 : 0 ≤ x) (h : ¬ 0 < x) : x = 0 :=
  le_antisymm (not_lt.mp h) h0

lemma exists_pos_of_sum (hG : Good M) (a b : Fin 2) : ∃ i, 0 < M i a b := by
  have h := hG.fpos a b
  by_contra hc
  push Not at hc
  have : ∑ i, M i a b ≤ 0 := Finset.sum_nonpos (fun i _ => hc i)
  linarith

lemma rect1 (hG : Good M) (i : Fin k) (a a' b b' : Fin 2) :
    0 < M i a b → 0 < M i a b' → 0 < M i a' b → 0 < M i a' b' := by
  have := hG.rect {i} a a' b b'
  simpa using this

lemma bro1 (hG : Good M) (i : Fin k) (h : ∀ a b, 0 < M i a b) :
    M i 0 0 * M i 1 1 = M i 0 1 * M i 1 0 := by
  obtain ⟨j, hj⟩ := exists_ne1 hG.k3 i
  have := hG.bro {i} (ne_univ_of_notMem (x := j) (by simp [hj])) (by simpa using h)
  simpa using this

lemma rect2 (hG : Good M) {i j : Fin k} (hij : i ≠ j) (a a' b b' : Fin 2) :
    0 < M i a b + M j a b → 0 < M i a b' + M j a b' → 0 < M i a' b + M j a' b →
      0 < M i a' b' + M j a' b' := by
  have := hG.rect {i, j} a a' b b'
  simpa [sum_pair hij] using this

lemma bro2 (hG : Good M) {i j : Fin k} (hij : i ≠ j) (h : ∀ a b, 0 < M i a b + M j a b) :
    (M i 0 0 + M j 0 0) * (M i 1 1 + M j 1 1) = (M i 0 1 + M j 0 1) * (M i 1 0 + M j 1 0) := by
  obtain ⟨l, hli, hlj⟩ := exists_ne2 hG.k3 i j
  have := hG.bro {i, j} (ne_univ_of_notMem (x := l) (by simp [hli, hlj]))
    (by simpa [sum_pair hij] using h)
  simpa [sum_pair hij] using this

lemma sum3 {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (a b : Fin 2) :
    ∑ x ∈ ({i, j, l} : Finset (Fin k)), M x a b = M i a b + M j a b + M l a b := by
  rw [sum_insert (by simp [hij, hil]), sum_pair hjl]; ring

lemma rect3 (hG : Good M) {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a a' b b' : Fin 2) :
    0 < M i a b + M j a b + M l a b → 0 < M i a b' + M j a b' + M l a b' →
      0 < M i a' b + M j a' b + M l a' b → 0 < M i a' b' + M j a' b' + M l a' b' := by
  have := hG.rect {i, j, l} a a' b b'
  simpa only [sum3 hij hil hjl] using this

lemma bro3 (hG : Good M) {i j l m : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hmi : m ≠ i) (hmj : m ≠ j) (hml : m ≠ l)
    (h : ∀ a b, 0 < M i a b + M j a b + M l a b) :
    (M i 0 0 + M j 0 0 + M l 0 0) * (M i 1 1 + M j 1 1 + M l 1 1) =
      (M i 0 1 + M j 0 1 + M l 0 1) * (M i 1 0 + M j 1 0 + M l 1 0) := by
  have := hG.bro {i, j, l} (ne_univ_of_notMem (x := m) (by simp [hmi, hmj, hml]))
    (by simpa only [sum3 hij hil hjl] using h)
  simpa only [sum3 hij hil hjl] using this

/-- sums over the complement of two indices -/
lemma sum_split2 {j l : Fin k} (hjl : j ≠ l) (f : Fin k → ℝ) :
    ∑ x, f x = f j + f l + ∑ x ∈ (univ.erase j).erase l, f x := by
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hjl, mem_univ l⟩)]
  ring

lemma sum_erase1 {j l : Fin k} (hjl : j ≠ l) (f : Fin k → ℝ) :
    ∑ x ∈ univ.erase l, f x = f j + ∑ x ∈ (univ.erase j).erase l, f x := by
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hjl, mem_univ j⟩), erase_right_comm]

lemma sum_erase1' {j l : Fin k} (hjl : j ≠ l) (f : Fin k → ℝ) :
    ∑ x ∈ univ.erase j, f x = f l + ∑ x ∈ (univ.erase j).erase l, f x := by
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hjl, mem_univ l⟩)]

lemma le_sum_of_mem (hG : Good M) {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) (a b : Fin 2) :
    M i a b ≤ ∑ x ∈ S, M x a b :=
  single_le_sum (fun x _ => hG.nn x a b) hi

lemma all_pos_of {X : Fin 2 → Fin 2 → ℝ} (h00 : 0 < X 0 0) (h01 : 0 < X 0 1)
    (h10 : 0 < X 1 0) (h11 : 0 < X 1 1) : ∀ a b, 0 < X a b := by
  intro a b; fin_cases a <;> fin_cases b <;> assumption

lemma pos_pos_of_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x * y) : 0 < x ∧ 0 < y := by
  constructor
  · rcases hx.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h
  · rcases hy.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h

lemma D_zero_partner (hG : Good M) {i j : Fin k} (hi : ∀ a b, 0 < M i a b)
    (hDi : M i 0 0 * M i 1 1 = M i 0 1 * M i 1 0)
    (hDij : (M i 0 0 + M j 0 0) * (M i 1 1 + M j 1 1) =
      (M i 0 1 + M j 0 1) * (M i 1 0 + M j 1 0)) :
    M j 0 0 * M j 1 1 = M j 0 1 * M j 1 0 := by
  have n00 := hG.nn j 0 0; have n01 := hG.nn j 0 1
  have n10 := hG.nn j 1 0; have n11 := hG.nn j 1 1
  have p00 := hi 0 0; have p01 := hi 0 1; have p10 := hi 1 0; have p11 := hi 1 1
  by_contra hne
  have hfull : ¬ (∀ a b, 0 < M j a b) := fun h => hne (bro1 hG j h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : 0 < M j 0 1 * M j 1 0 := by nlinarith [mul_nonneg n00 n11]
    obtain ⟨h01, h10⟩ := pos_pos_of_mul n01 n10 hp
    have z00 : M j 0 0 = 0 := by
      by_contra h
      have h00 := pos_of_ne n00 h
      have h11 := rect1 hG j 0 1 0 1 h00 h01 h10
      exact hfull (all_pos_of h00 h01 h10 h11)
    have z11 : M j 1 1 = 0 := by
      by_contra h
      have h11 := pos_of_ne n11 h
      have h00 := rect1 hG j 1 0 1 0 h11 h10 h01
      exact hfull (all_pos_of h00 h01 h10 h11)
    rw [z00, z11] at hDij
    nlinarith [mul_pos p01 h10, mul_pos h01 p10, mul_pos h01 h10]
  · have hp : 0 < M j 0 0 * M j 1 1 := by nlinarith [mul_nonneg n01 n10]
    obtain ⟨h00, h11⟩ := pos_pos_of_mul n00 n11 hp
    have z01 : M j 0 1 = 0 := by
      by_contra h
      have h01 := pos_of_ne n01 h
      have h10 := rect1 hG j 0 1 1 0 h01 h00 h11
      exact hfull (all_pos_of h00 h01 h10 h11)
    have z10 : M j 1 0 = 0 := by
      by_contra h
      have h10 := pos_of_ne n10 h
      have h01 := rect1 hG j 1 0 0 1 h10 h11 h00
      exact hfull (all_pos_of h00 h01 h10 h11)
    rw [z01, z10] at hDij
    nlinarith [mul_pos p00 h11, mul_pos h00 p11, mul_pos h00 h11]

lemma inner_zero (hG : Good M) {i j l : Fin k} (hjl : j ≠ l)
    (hi : ∀ a b, 0 < M i a b)
    (hDi : M i 0 0 * M i 1 1 = M i 0 1 * M i 1 0)
    (hDij : (M i 0 0 + M j 0 0) * (M i 1 1 + M j 1 1) =
      (M i 0 1 + M j 0 1) * (M i 1 0 + M j 1 0))
    (hDil : (M i 0 0 + M l 0 0) * (M i 1 1 + M l 1 1) =
      (M i 0 1 + M l 0 1) * (M i 1 0 + M l 1 0)) :
    M j 0 0 * M l 1 1 + M j 1 1 * M l 0 0 - M j 0 1 * M l 1 0 - M j 1 0 * M l 0 1 = 0 := by
  have hDj := D_zero_partner hG hi hDi hDij
  have hDl := D_zero_partner hG hi hDi hDil
  have nj : ∀ a b, 0 ≤ M j a b := hG.nn j
  have nl : ∀ a b, 0 ≤ M l a b := hG.nn l
  by_contra hne
  have hpair : ¬ (∀ a b, 0 < M j a b + M l a b) := by
    intro h
    have := bro2 hG hjl h
    apply hne
    linear_combination this - hDj - hDl
  have hprod : (0 < M j 0 0 * M l 1 1 ∨ 0 < M j 1 1 * M l 0 0) ∨
      (0 < M j 0 1 * M l 1 0 ∨ 0 < M j 1 0 * M l 0 1) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
    apply hne
    have e1 := le_antisymm c1 (mul_nonneg (nj 0 0) (nl 1 1))
    have e2 := le_antisymm c2 (mul_nonneg (nj 1 1) (nl 0 0))
    have e3 := le_antisymm c3 (mul_nonneg (nj 0 1) (nl 1 0))
    have e4 := le_antisymm c4 (mul_nonneg (nj 1 0) (nl 0 1))
    rw [e1, e2, e3, e4]; ring
  obtain ⟨a₀, b₀, hab₀⟩ := hG.nz j
  rcases hprod with hd | ha
  · have hpp : 0 < M j 0 0 + M l 0 0 ∧ 0 < M j 1 1 + M l 1 1 := by
      rcases hd with h | h
      · obtain ⟨h1, h2⟩ := pos_pos_of_mul (nj 0 0) (nl 1 1) h
        constructor <;> linarith [nj 1 1, nl 0 0]
      · obtain ⟨h1, h2⟩ := pos_pos_of_mul (nj 1 1) (nl 0 0) h
        constructor <;> linarith [nj 0 0, nl 1 1]
    obtain ⟨p00, p11⟩ := hpp
    have z01 : ¬ 0 < M j 0 1 + M l 0 1 := by
      intro h01
      have h10 := rect2 hG hjl 0 1 1 0 h01 p00 p11
      exact hpair (all_pos_of p00 h01 h10 p11)
    have z10 : ¬ 0 < M j 1 0 + M l 1 0 := by
      intro h10
      have h01 := rect2 hG hjl 1 0 0 1 h10 p11 p00
      exact hpair (all_pos_of p00 h01 h10 p11)
    have zj01 : M j 0 1 = 0 := by linarith [nj 0 1, nl 0 1, not_lt.mp z01]
    have zj10 : M j 1 0 = 0 := by linarith [nj 1 0, nl 1 0, not_lt.mp z10]
    have hj : 0 < M j 0 0 ∨ 0 < M j 1 1 := by
      fin_cases a₀ <;> fin_cases b₀
      · exact Or.inl hab₀
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab₀; linarith
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab₀; linarith
      · exact Or.inr hab₀
    rw [zj01, zj10] at hDij
    rcases hj with h | h
    · nlinarith [hi 0 0, hi 1 1, nj 0 0, nj 1 1, mul_pos h (hi 1 1), mul_nonneg (nj 0 0) (nj 1 1),
        mul_nonneg (hi 0 0).le (nj 1 1)]
    · nlinarith [hi 0 0, hi 1 1, nj 0 0, nj 1 1, mul_pos (hi 0 0) h, mul_nonneg (nj 0 0) (nj 1 1),
        mul_nonneg (nj 0 0) (hi 1 1).le]
  · have hpp : 0 < M j 0 1 + M l 0 1 ∧ 0 < M j 1 0 + M l 1 0 := by
      rcases ha with h | h
      · obtain ⟨h1, h2⟩ := pos_pos_of_mul (nj 0 1) (nl 1 0) h
        constructor <;> linarith [nj 1 0, nl 0 1]
      · obtain ⟨h1, h2⟩ := pos_pos_of_mul (nj 1 0) (nl 0 1) h
        constructor <;> linarith [nj 0 1, nl 1 0]
    obtain ⟨p01, p10⟩ := hpp
    have z00 : ¬ 0 < M j 0 0 + M l 0 0 := by
      intro h00
      have h11 := rect2 hG hjl 0 1 0 1 h00 p01 p10
      exact hpair (all_pos_of h00 p01 p10 h11)
    have z11 : ¬ 0 < M j 1 1 + M l 1 1 := by
      intro h11
      have h00 := rect2 hG hjl 1 0 1 0 h11 p10 p01
      exact hpair (all_pos_of h00 p01 p10 h11)
    have zj00 : M j 0 0 = 0 := by linarith [nj 0 0, nl 0 0, not_lt.mp z00]
    have zj11 : M j 1 1 = 0 := by linarith [nj 1 1, nl 1 1, not_lt.mp z11]
    have hj : 0 < M j 0 1 ∨ 0 < M j 1 0 := by
      fin_cases a₀ <;> fin_cases b₀
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab₀; linarith
      · exact Or.inl hab₀
      · exact Or.inr hab₀
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hab₀; linarith
    rw [zj00, zj11] at hDij
    rcases hj with h | h
    · nlinarith [hi 0 1, hi 1 0, nj 0 1, nj 1 0, mul_pos h (hi 1 0), mul_nonneg (nj 0 1) (nj 1 0),
        mul_nonneg (hi 0 1).le (nj 1 0)]
    · nlinarith [hi 0 1, hi 1 0, nj 0 1, nj 1 0, mul_pos (hi 0 1) h, mul_nonneg (nj 0 1) (nj 1 0),
        mul_nonneg (nj 0 1) (hi 1 0).le]

lemma no_full (hG : Good M) (i : Fin k) : ¬ (∀ a b, 0 < M i a b) := by
  intro hi
  obtain ⟨j, hji⟩ := exists_ne1 hG.k3 i
  obtain ⟨l, hli, hlj⟩ := exists_ne2 hG.k3 i j
  have hij : i ≠ j := Ne.symm hji
  have hil : i ≠ l := Ne.symm hli
  have hjl : j ≠ l := Ne.symm hlj
  have nn := hG.nn
  have hDi := bro1 hG i hi
  have hDij := bro2 hG hij (fun a b => by linarith [hi a b, nn j a b])
  have hDil := bro2 hG hil (fun a b => by linarith [hi a b, nn l a b])
  apply hG.fdet
  rcases (show k = 3 ∨ 4 ≤ k by have := hG.k3; omega) with hk3 | hk4
  · have hU := univ_eq_three hk3 hij hil hjl
    simp only [hU, sum3 hij hil hjl]
    have hin := inner_zero hG hjl hi hDi hDij hDil
    linear_combination hDij + hDil - hDi + hin
  · obtain ⟨m, hmi, hmj, hml⟩ := exists_ne3 hk4 i j l
    have hDijl := bro3 hG hij hil hjl hmi hmj hml
      (fun a b => by linarith [hi a b, nn j a b, nn l a b])
    have hiW : i ∈ (univ.erase j).erase l := by simp [hij, hil]
    have Wpos : ∀ a b, 0 < ∑ x ∈ (univ.erase j).erase l, M x a b :=
      fun a b => lt_of_lt_of_le (hi a b) (le_sum_of_mem hG hiW a b)
    have hW := hG.bro ((univ.erase j).erase l) (ne_univ_of_notMem (x := j) (by simp)) Wpos
    have hWj := hG.bro (univ.erase l) (ne_univ_of_notMem (x := l) (by simp))
      (fun a b => by rw [sum_erase1 hjl]; linarith [nn j a b, Wpos a b])
    have hWl := hG.bro (univ.erase j) (ne_univ_of_notMem (x := j) (by simp))
      (fun a b => by rw [sum_erase1' hjl]; linarith [nn l a b, Wpos a b])
    simp only [sum_erase1 hjl] at hWj
    simp only [sum_erase1' hjl] at hWl
    simp only [sum_split2 hjl]
    linear_combination hWj + hWl - hW + hDijl - hDij - hDil + hDi

lemma entry_cases {X : Fin 2 → Fin 2 → ℝ} {P : Prop} (h : ∃ a b, 0 < X a b)
    (h00 : 0 < X 0 0 → P) (h01 : 0 < X 0 1 → P) (h10 : 0 < X 1 0 → P) (h11 : 0 < X 1 1 → P) :
    P := by
  obtain ⟨a, b, hab⟩ := h
  fin_cases a <;> fin_cases b
  · exact h00 hab
  · exact h01 hab
  · exact h10 hab
  · exact h11 hab

lemma no_two_row1 (hG : Good M) {j j' : Fin k} (hjj : j ≠ j')
    (hj : M j 0 0 = 0 ∧ M j 0 1 = 0 ∧ 0 < M j 1 0 ∧ 0 < M j 1 1)
    (hj' : M j' 0 0 = 0 ∧ M j' 0 1 = 0 ∧ 0 < M j' 1 0 ∧ 0 < M j' 1 1) : False := by
  obtain ⟨a00, a01, a10, a11⟩ := hj
  obtain ⟨b00, b01, b10, b11⟩ := hj'
  have nn := hG.nn
  have Wnn : ∀ a b, 0 ≤ ∑ x ∈ (univ.erase j).erase j', M x a b :=
    fun a b => sum_nonneg (fun x _ => nn x a b)
  have W00 : 0 < ∑ x ∈ (univ.erase j).erase j', M x 0 0 := by
    have := hG.fpos 0 0; rw [sum_split2 hjj] at this; linarith
  have W01 : 0 < ∑ x ∈ (univ.erase j).erase j', M x 0 1 := by
    have := hG.fpos 0 1; rw [sum_split2 hjj] at this; linarith
  have hW : (∑ x ∈ (univ.erase j).erase j', M x 0 0) * (∑ x ∈ (univ.erase j).erase j', M x 1 1) =
      (∑ x ∈ (univ.erase j).erase j', M x 0 1) * (∑ x ∈ (univ.erase j).erase j', M x 1 0) := by
    by_cases h10 : 0 < ∑ x ∈ (univ.erase j).erase j', M x 1 0
    · have h11 := hG.rect ((univ.erase j).erase j') 0 1 0 1 W00 W01 h10
      exact hG.bro _ (ne_univ_of_notMem (x := j) (by simp)) (all_pos_of W00 W01 h10 h11)
    by_cases h11 : 0 < ∑ x ∈ (univ.erase j).erase j', M x 1 1
    · exact absurd (hG.rect ((univ.erase j).erase j') 0 1 1 0 W01 W00 h11) h10
    · rw [eq_zero_of_not_pos (Wnn 1 0) h10, eq_zero_of_not_pos (Wnn 1 1) h11]; ring
  have hWj := hG.bro (univ.erase j') (ne_univ_of_notMem (x := j') (by simp))
    (all_pos_of (X := fun a b => ∑ x ∈ univ.erase j', M x a b)
      (by rw [sum_erase1 hjj]; linarith)
      (by rw [sum_erase1 hjj]; linarith)
      (by rw [sum_erase1 hjj]; linarith [Wnn 1 0])
      (by rw [sum_erase1 hjj]; linarith [Wnn 1 1]))
  have hWj' := hG.bro (univ.erase j) (ne_univ_of_notMem (x := j) (by simp))
    (all_pos_of (X := fun a b => ∑ x ∈ univ.erase j, M x a b)
      (by rw [sum_erase1' hjj]; linarith)
      (by rw [sum_erase1' hjj]; linarith)
      (by rw [sum_erase1' hjj]; linarith [Wnn 1 0])
      (by rw [sum_erase1' hjj]; linarith [Wnn 1 1]))
  simp only [sum_erase1 hjj] at hWj
  simp only [sum_erase1' hjj] at hWj'
  apply hG.fdet
  simp only [sum_split2 hjj]
  rw [a00, a01] at hWj ⊢
  rw [b00, b01] at hWj' ⊢
  linear_combination hWj + hWj' - hW

lemma no_two_row0 (hG : Good M) {j j' : Fin k} (hjj : j ≠ j')
    (hj : M j 1 0 = 0 ∧ M j 1 1 = 0 ∧ 0 < M j 0 0 ∧ 0 < M j 0 1)
    (hj' : M j' 1 0 = 0 ∧ M j' 1 1 = 0 ∧ 0 < M j' 0 0 ∧ 0 < M j' 0 1) : False :=
  no_two_row1 (good_rowSwap hG) hjj (by simpa using hj) (by simpa using hj')

lemma no_row0 (hG : Good M) (i : Fin k) : ¬ (0 < M i 0 0 ∧ 0 < M i 0 1) := by
  rintro ⟨h00, h01⟩
  have nn := hG.nn
  have hi10 : M i 1 0 = 0 := by
    by_contra h
    have h10 := pos_of_ne (nn i 1 0) h
    have h11 := rect1 hG i 0 1 0 1 h00 h01 h10
    exact no_full hG i (all_pos_of h00 h01 h10 h11)
  have hi11 : M i 1 1 = 0 := by
    by_contra h
    have h11 := pos_of_ne (nn i 1 1) h
    have h10 := rect1 hG i 0 1 1 0 h01 h00 h11
    exact no_full hG i (all_pos_of h00 h01 h10 h11)
  have hrow1 : ∀ j, (0 < M j 1 0 ∨ 0 < M j 1 1) →
      (M j 0 0 = 0 ∧ M j 0 1 = 0 ∧ 0 < M j 1 0 ∧ 0 < M j 1 1) := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; rcases hj with h | h <;> linarith
    have q00 : 0 < M i 0 0 + M j 0 0 := by linarith [nn j 0 0]
    have q01 : 0 < M i 0 1 + M j 0 1 := by linarith [nn j 0 1]
    have hfull2 : 0 < M i 1 0 + M j 1 0 ∧ 0 < M i 1 1 + M j 1 1 := by
      rcases hj with h | h
      · have q10 : 0 < M i 1 0 + M j 1 0 := by linarith
        exact ⟨q10, rect2 hG (Ne.symm hji) 0 1 0 1 q00 q01 q10⟩
      · have q11 : 0 < M i 1 1 + M j 1 1 := by linarith
        exact ⟨rect2 hG (Ne.symm hji) 0 1 1 0 q01 q00 q11, q11⟩
    have j10 : 0 < M j 1 0 := by linarith [hfull2.1]
    have j11 : 0 < M j 1 1 := by linarith [hfull2.2]
    refine ⟨?_, ?_, j10, j11⟩
    · by_contra h
      have j00 := pos_of_ne (nn j 0 0) h
      have j01 := rect1 hG j 1 0 0 1 j10 j11 j00
      exact no_full hG j (all_pos_of j00 j01 j10 j11)
    · by_contra h
      have j01 := pos_of_ne (nn j 0 1) h
      have j00 := rect1 hG j 1 0 1 0 j11 j10 j01
      exact no_full hG j (all_pos_of j00 j01 j10 j11)
  obtain ⟨j, hj⟩ := exists_pos_of_sum hG 1 0
  have hjr := hrow1 j (Or.inl hj)
  obtain ⟨l, hli, hlj⟩ := exists_ne2 hG.k3 i j
  by_cases hl1 : 0 < M l 1 0 ∨ 0 < M l 1 1
  · exact no_two_row1 hG (Ne.symm hlj) hjr (hrow1 l hl1)
  · push Not at hl1
    have l10 : M l 1 0 = 0 := le_antisymm hl1.1 (nn l 1 0)
    have l11 : M l 1 1 = 0 := le_antisymm hl1.2 (nn l 1 1)
    have r10 : 0 < M j 1 0 + M l 1 0 := by linarith [hjr.2.2.1]
    have r11 : 0 < M j 1 1 + M l 1 1 := by linarith [hjr.2.2.2]
    have hjl : j ≠ l := Ne.symm hlj
    have hrow0 : 0 < M l 0 0 ∧ 0 < M l 0 1 := by
      apply entry_cases (hG.nz l)
      · intro h
        have r00 : 0 < M j 0 0 + M l 0 0 := by linarith [nn j 0 0]
        have r01 := rect2 hG hjl 1 0 0 1 r10 r11 r00
        constructor <;> linarith [hjr.1, hjr.2.1]
      · intro h
        have r01 : 0 < M j 0 1 + M l 0 1 := by linarith [nn j 0 1]
        have r00 := rect2 hG hjl 1 0 1 0 r11 r10 r01
        constructor <;> linarith [hjr.1, hjr.2.1]
      · intro h; linarith
      · intro h; linarith
    exact no_two_row0 hG (Ne.symm hli) ⟨hi10, hi11, h00, h01⟩ ⟨l10, l11, hrow0.1, hrow0.2⟩

lemma no_row1 (hG : Good M) (i : Fin k) : ¬ (0 < M i 1 0 ∧ 0 < M i 1 1) := by
  have := no_row0 (good_rowSwap hG) i
  simpa using this

lemma no_col0 (hG : Good M) (i : Fin k) : ¬ (0 < M i 0 0 ∧ 0 < M i 1 0) := by
  have := no_row0 (good_transpose hG) i
  simpa using this

lemma no_col1 (hG : Good M) (i : Fin k) : ¬ (0 < M i 0 1 ∧ 0 < M i 1 1) := by
  have := no_row0 (good_transpose (good_colSwap hG)) i
  simpa using this

lemma no_single00 (hG : Good M) (i : Fin k) :
    ¬ (0 < M i 0 0 ∧ M i 0 1 = 0 ∧ M i 1 0 = 0 ∧ M i 1 1 = 0) := by
  rintro ⟨h00, z01, z10, z11⟩
  have nn := hG.nn
  obtain ⟨l, hl⟩ := exists_pos_of_sum hG 1 0
  have hli : l ≠ i := by rintro rfl; linarith
  have l00 : M l 0 0 = 0 := eq_zero_of_not_pos (nn l 0 0) (fun h => no_col0 hG l ⟨h, hl⟩)
  have l11 : M l 1 1 = 0 := eq_zero_of_not_pos (nn l 1 1) (fun h => no_row1 hG l ⟨hl, h⟩)
  have l01 : M l 0 1 = 0 := by
    by_contra h
    have hp := pos_of_ne (nn l 0 1) h
    have := rect2 hG (Ne.symm hli) 0 1 0 1 (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨m, hm⟩ := exists_pos_of_sum hG 0 1
  have hmi : m ≠ i := by rintro rfl; linarith
  have m00 : M m 0 0 = 0 := eq_zero_of_not_pos (nn m 0 0) (fun h => no_row0 hG m ⟨h, hm⟩)
  have m11 : M m 1 1 = 0 := eq_zero_of_not_pos (nn m 1 1) (fun h => no_col1 hG m ⟨hm, h⟩)
  have m10 : M m 1 0 = 0 := by
    by_contra h
    have hp := pos_of_ne (nn m 1 0) h
    have := rect2 hG (Ne.symm hmi) 0 1 0 1 (by linarith) (by linarith) (by linarith)
    linarith
  have hlm : l ≠ m := by rintro rfl; linarith
  have := rect3 hG (Ne.symm hli) (Ne.symm hmi) hlm 0 1 0 1 (by linarith) (by linarith)
    (by linarith)
  linarith

lemma no_single11 (hG : Good M) (i : Fin k) :
    ¬ (0 < M i 1 1 ∧ M i 1 0 = 0 ∧ M i 0 1 = 0 ∧ M i 0 0 = 0) := by
  have := no_single00 (good_bothSwap hG) i
  simpa using this

lemma no_single01 (hG : Good M) (i : Fin k) :
    ¬ (0 < M i 0 1 ∧ M i 0 0 = 0 ∧ M i 1 1 = 0 ∧ M i 1 0 = 0) := by
  have := no_single00 (good_colSwap hG) i
  simpa using this

lemma no_single10 (hG : Good M) (i : Fin k) :
    ¬ (0 < M i 1 0 ∧ M i 1 1 = 0 ∧ M i 0 0 = 0 ∧ M i 0 1 = 0) := by
  have := no_single00 (good_rowSwap hG) i
  simpa using this

lemma type_cases (hG : Good M) (i : Fin k) :
    (0 < M i 0 0 ∧ 0 < M i 1 1 ∧ M i 0 1 = 0 ∧ M i 1 0 = 0) ∨
    (0 < M i 0 1 ∧ 0 < M i 1 0 ∧ M i 0 0 = 0 ∧ M i 1 1 = 0) := by
  have nn := hG.nn i
  apply entry_cases (hG.nz i)
  · intro h00
    have z01 := eq_zero_of_not_pos (nn 0 1) (fun h => no_row0 hG i ⟨h00, h⟩)
    have z10 := eq_zero_of_not_pos (nn 1 0) (fun h => no_col0 hG i ⟨h00, h⟩)
    have p11 : 0 < M i 1 1 := by
      by_contra h
      exact no_single00 hG i ⟨h00, z01, z10, eq_zero_of_not_pos (nn 1 1) h⟩
    exact Or.inl ⟨h00, p11, z01, z10⟩
  · intro h01
    have z00 := eq_zero_of_not_pos (nn 0 0) (fun h => no_row0 hG i ⟨h, h01⟩)
    have z11 := eq_zero_of_not_pos (nn 1 1) (fun h => no_col1 hG i ⟨h01, h⟩)
    have p10 : 0 < M i 1 0 := by
      by_contra h
      exact no_single01 hG i ⟨h01, z00, z11, eq_zero_of_not_pos (nn 1 0) h⟩
    exact Or.inr ⟨h01, p10, z00, z11⟩
  · intro h10
    have z11 := eq_zero_of_not_pos (nn 1 1) (fun h => no_row1 hG i ⟨h10, h⟩)
    have z00 := eq_zero_of_not_pos (nn 0 0) (fun h => no_col0 hG i ⟨h, h10⟩)
    have p01 : 0 < M i 0 1 := by
      by_contra h
      exact no_single10 hG i ⟨h10, z11, z00, eq_zero_of_not_pos (nn 0 1) h⟩
    exact Or.inr ⟨p01, h10, z00, z11⟩
  · intro h11
    have z10 := eq_zero_of_not_pos (nn 1 0) (fun h => no_row1 hG i ⟨h, h11⟩)
    have z01 := eq_zero_of_not_pos (nn 0 1) (fun h => no_col1 hG i ⟨h, h11⟩)
    have p00 : 0 < M i 0 0 := by
      by_contra h
      exact no_single11 hG i ⟨h11, z10, z01, eq_zero_of_not_pos (nn 0 0) h⟩
    exact Or.inl ⟨p00, h11, z01, z10⟩

lemma K1 (hG : Good M) {d₁ d₂ a₁ a₂ : Fin k} (hd : d₁ ≠ d₂) (ha : a₁ ≠ a₂)
    (h1 : 0 < M d₁ 0 0 ∧ 0 < M d₁ 1 1 ∧ M d₁ 0 1 = 0 ∧ M d₁ 1 0 = 0)
    (h2 : 0 < M d₂ 0 0 ∧ 0 < M d₂ 1 1 ∧ M d₂ 0 1 = 0 ∧ M d₂ 1 0 = 0)
    (h3 : 0 < M a₁ 0 1 ∧ 0 < M a₁ 1 0 ∧ M a₁ 0 0 = 0 ∧ M a₁ 1 1 = 0)
    (h4 : 0 < M a₂ 0 1 ∧ 0 < M a₂ 1 0 ∧ M a₂ 0 0 = 0 ∧ M a₂ 1 1 = 0) : False := by
  have hda : d₁ ≠ a₁ := by rintro rfl; linarith [h1.1, h3.2.2.1]
  have hd2a1 : d₂ ≠ a₁ := by rintro rfl; linarith [h2.1, h3.2.2.1]
  have ha2d1 : a₂ ≠ d₁ := by rintro rfl; linarith [h1.1, h4.2.2.1]
  have nn := hG.nn
  have hd2 : d₂ ∈ (univ.erase d₁).erase a₁ := by simp [hd2a1, Ne.symm hd]
  have ha2 : a₂ ∈ (univ.erase d₁).erase a₁ := by simp [ha2d1, Ne.symm ha]
  have W00 := lt_of_lt_of_le h2.1 (le_sum_of_mem hG hd2 0 0)
  have W11 := lt_of_lt_of_le h2.2.1 (le_sum_of_mem hG hd2 1 1)
  have W01 := lt_of_lt_of_le h4.1 (le_sum_of_mem hG ha2 0 1)
  have W10 := lt_of_lt_of_le h4.2.1 (le_sum_of_mem hG ha2 1 0)
  have hW := hG.bro _ (ne_univ_of_notMem (x := d₁) (by simp)) (all_pos_of W00 W01 W10 W11)
  have hWd := hG.bro (univ.erase a₁) (ne_univ_of_notMem (x := a₁) (by simp))
    (all_pos_of (X := fun a b => ∑ x ∈ univ.erase a₁, M x a b)
      (by rw [sum_erase1 hda]; linarith [nn d₁ 0 0])
      (by rw [sum_erase1 hda]; linarith [nn d₁ 0 1])
      (by rw [sum_erase1 hda]; linarith [nn d₁ 1 0])
      (by rw [sum_erase1 hda]; linarith [nn d₁ 1 1]))
  have hWa := hG.bro (univ.erase d₁) (ne_univ_of_notMem (x := d₁) (by simp))
    (all_pos_of (X := fun a b => ∑ x ∈ univ.erase d₁, M x a b)
      (by rw [sum_erase1' hda]; linarith [nn a₁ 0 0])
      (by rw [sum_erase1' hda]; linarith [nn a₁ 0 1])
      (by rw [sum_erase1' hda]; linarith [nn a₁ 1 0])
      (by rw [sum_erase1' hda]; linarith [nn a₁ 1 1]))
  simp only [sum_erase1 hda] at hWd
  simp only [sum_erase1' hda] at hWa
  apply hG.fdet
  simp only [sum_split2 hda]
  rw [h1.2.2.1, h1.2.2.2] at hWd ⊢
  rw [h3.2.2.1, h3.2.2.2] at hWa ⊢
  linear_combination hWd + hWa - hW

lemma K2 (hG : Good M) {d a₁ a₂ m : Fin k} (ha : a₁ ≠ a₂)
    (hm1 : m ≠ d) (hm2 : m ≠ a₁) (hm3 : m ≠ a₂)
    (h1 : 0 < M d 0 0 ∧ 0 < M d 1 1 ∧ M d 0 1 = 0 ∧ M d 1 0 = 0)
    (h3 : 0 < M a₁ 0 1 ∧ 0 < M a₁ 1 0 ∧ M a₁ 0 0 = 0 ∧ M a₁ 1 1 = 0)
    (h4 : 0 < M a₂ 0 1 ∧ 0 < M a₂ 1 0 ∧ M a₂ 0 0 = 0 ∧ M a₂ 1 1 = 0) : False := by
  have hda1 : d ≠ a₁ := by rintro rfl; linarith [h1.1, h3.2.2.1]
  have hda2 : d ≠ a₂ := by rintro rfl; linarith [h1.1, h4.2.2.1]
  have nn := hG.nn
  have hD1 := bro2 hG hda1 (all_pos_of (X := fun a b => M d a b + M a₁ a b)
    (by linarith [nn a₁ 0 0]) (by linarith [nn d 0 1]) (by linarith [nn d 1 0])
    (by linarith [nn a₁ 1 1]))
  have hD2 := bro2 hG hda2 (all_pos_of (X := fun a b => M d a b + M a₂ a b)
    (by linarith [nn a₂ 0 0]) (by linarith [nn d 0 1]) (by linarith [nn d 1 0])
    (by linarith [nn a₂ 1 1]))
  have hD3 := bro3 hG hda1 hda2 ha hm1 hm2 hm3
    (all_pos_of (X := fun a b => M d a b + M a₁ a b + M a₂ a b)
      (by linarith [nn a₁ 0 0, nn a₂ 0 0]) (by linarith [nn d 0 1, nn a₂ 0 1])
      (by linarith [nn d 1 0, nn a₂ 1 0]) (by linarith [nn a₁ 1 1, nn a₂ 1 1]))
  rw [h1.2.2.1, h1.2.2.2, h3.2.2.1, h3.2.2.2] at hD1
  rw [h1.2.2.1, h1.2.2.2, h4.2.2.1, h4.2.2.2] at hD2
  rw [h1.2.2.1, h1.2.2.2, h3.2.2.1, h3.2.2.2, h4.2.2.1, h4.2.2.2] at hD3
  nlinarith [mul_pos h1.1 h1.2.1, mul_pos h3.1 h4.2.1, mul_pos h4.1 h3.2.1]

lemma K2' (hG : Good M) {a d₁ d₂ m : Fin k} (hd : d₁ ≠ d₂)
    (hm1 : m ≠ a) (hm2 : m ≠ d₁) (hm3 : m ≠ d₂)
    (h1 : 0 < M a 0 1 ∧ 0 < M a 1 0 ∧ M a 0 0 = 0 ∧ M a 1 1 = 0)
    (h3 : 0 < M d₁ 0 0 ∧ 0 < M d₁ 1 1 ∧ M d₁ 0 1 = 0 ∧ M d₁ 1 0 = 0)
    (h4 : 0 < M d₂ 0 0 ∧ 0 < M d₂ 1 1 ∧ M d₂ 0 1 = 0 ∧ M d₂ 1 0 = 0) : False :=
  K2 (good_colSwap hG) hd hm1 hm2 hm3 (by simpa using h1) (by simpa using h3) (by simpa using h4)

end helpers

end P2M_edca89ec

open P2M_edca89ec in
theorem solution {k : ℕ} (M : Fin k → Fin 2 → Fin 2 → ℝ)
    (hnn : ∀ i a b, 0 ≤ M i a b) (hnz : ∀ i, M i ≠ 0) (hk : 3 ≤ k)
    (hrect : ∀ S : Finset (Fin k), RectangularSupport (fun a b => ∑ i ∈ S, M i a b))
    (hproper : ∀ S : Finset (Fin k), S ≠ Finset.univ →
      BlockRankOne (fun a b => ∑ i ∈ S, M i a b))
    (hfull : ¬ BlockRankOne (fun a b => ∑ i, M i a b)) :
    k = 3 ∧ ∃ (π : Fin 3 ≃ Fin k) (ρ κ : Equiv.Perm (Fin 2)),
      (∀ j : Fin 3, j ≠ 2 →
        0 < M (π j) (ρ 0) (κ 0) ∧ 0 < M (π j) (ρ 1) (κ 1) ∧
        M (π j) (ρ 0) (κ 1) = 0 ∧ M (π j) (ρ 1) (κ 0) = 0) ∧
      (0 < M (π 2) (ρ 0) (κ 1) ∧ 0 < M (π 2) (ρ 1) (κ 0) ∧
        M (π 2) (ρ 0) (κ 0) = 0 ∧ M (π 2) (ρ 1) (κ 1) = 0) := by
  have hG := good_of M hnn hnz hk hrect hproper hfull
  have htype := type_cases hG
  obtain ⟨d, hd⟩ : ∃ d, 0 < M d 0 0 ∧ 0 < M d 1 1 ∧ M d 0 1 = 0 ∧ M d 1 0 = 0 := by
    obtain ⟨d, hd⟩ := exists_pos_of_sum hG 0 0
    refine ⟨d, ?_⟩
    rcases htype d with h | h
    · exact h
    · exact absurd h.2.2.1 (ne_of_gt hd)
  obtain ⟨a, ha⟩ : ∃ a, 0 < M a 0 1 ∧ 0 < M a 1 0 ∧ M a 0 0 = 0 ∧ M a 1 1 = 0 := by
    obtain ⟨a, ha⟩ := exists_pos_of_sum hG 0 1
    refine ⟨a, ?_⟩
    rcases htype a with h | h
    · exact absurd h.2.2.1 (ne_of_gt ha)
    · exact h
  have hda : d ≠ a := by rintro rfl; linarith [hd.1, ha.2.2.1]
  obtain ⟨e, hed, hea⟩ := exists_ne2 hG.k3 d a
  rcases htype e with he | he
  · -- two diagonal summands d, e and one antidiagonal a
    have hall : ∀ f, f = d ∨ f = e ∨ f = a := by
      intro f
      by_contra hf
      push Not at hf
      obtain ⟨hfd, hfe, hfa⟩ := hf
      rcases htype f with hf' | hf'
      · exact K2' hG (Ne.symm hed) hfa hfd hfe ha hd he
      · exact K1 hG (Ne.symm hed) (Ne.symm hfa) hd he ha hf'
    let f : Fin 3 → Fin k := ![d, e, a]
    have finj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f]
    have fsurj : Function.Surjective f := by
      intro z
      rcases hall z with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    let π : Fin 3 ≃ Fin k := Equiv.ofBijective f ⟨finj, fsurj⟩
    have hk3 : k = 3 := by
      have := Fintype.card_congr π
      simpa using this.symm
    refine ⟨hk3, π, Equiv.refl _, Equiv.refl _, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hj
      rcases hj' with rfl | rfl
      · exact hd
      · exact he
    · exact ha
  · -- one diagonal summand d and two antidiagonal a, e
    have hall : ∀ f, f = d ∨ f = e ∨ f = a := by
      intro f
      by_contra hf
      push Not at hf
      obtain ⟨hfd, hfe, hfa⟩ := hf
      rcases htype f with hf' | hf'
      · exact K1 hG (Ne.symm hfd) (Ne.symm hea) hd hf' ha he
      · exact K2 hG (Ne.symm hea) hfd hfa hfe hd ha he
    let f : Fin 3 → Fin k := ![a, e, d]
    have finj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f]
    have fsurj : Function.Surjective f := by
      intro z
      rcases hall z with rfl | rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    let π : Fin 3 ≃ Fin k := Equiv.ofBijective f ⟨finj, fsurj⟩
    have hk3 : k = 3 := by
      have := Fintype.card_congr π
      simpa using this.symm
    have s0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left _ _
    have s1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right _ _
    refine ⟨hk3, π, Equiv.refl _, Equiv.swap 0 1, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hj
      rcases hj' with rfl | rfl
      · rw [s0, s1]; exact ha
      · rw [s0, s1]; exact he
    · rw [s0, s1]; exact hd
