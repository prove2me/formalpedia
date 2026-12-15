-- Prove2me | solution 1 for Prove2MeNumericalSemigroupLeafType.infinite_counterfamily
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:01:45.019716+00:00
-- url     : https://prove2.me/submissions/6447034f-46f3-4816-964a-cc53c8afa49a

import Definitions.hex_11.hex_01.Def_Prove2MeNumericalSemigroupLeafType

open Prove2MeNumericalSemigroupLeafType

open scoped BigOperators

namespace M148Aux

open Classical

def memB (s b : ℕ) : Prop := b < s ∨ ∃ q, q < s ∧ b = q * s

def SS (s : ℕ) : Set ℕ := {x | x = 0 ∨ (2*(s*s) ≤ x ∧ x < 4*(s*s) ∧
  (memB s (x - 2*(s*s)) ∨ 3*(s*s) ≤ x ∧ x ≤ 4*(s*s) - 2)) ∨ 4*(s*s) ≤ x}

lemma sq_ge (s : ℕ) (hs : 5 ≤ s) : 5 * s ≤ s * s := Nat.mul_le_mul_right s hs

lemma memB_le {s b : ℕ} (hs : 5 ≤ s) (h : memB s b) : b + s ≤ s * s := by
  have := sq_ge s hs
  rcases h with h | ⟨q, hq, rfl⟩
  · omega
  · have : (q+1)*s ≤ s*s := Nat.mul_le_mul_right s hq
    nlinarith

lemma memB_zero {s : ℕ} (hs : 5 ≤ s) : memB s 0 := Or.inl (by omega)
lemma memB_one {s : ℕ} (hs : 5 ≤ s) : memB s 1 := Or.inl (by omega)

noncomputable def TB (s : ℕ) : Finset ℕ := Finset.range s ∪ (Finset.Icc 1 (s-1)).image (fun q => q * s)

lemma mem_TB {s b : ℕ} (hs : 5 ≤ s) : b ∈ TB s ↔ memB s b := by
  unfold TB memB
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨q, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; left; simp; omega
      · exact Or.inr ⟨q, ⟨h0, by omega⟩, rfl⟩

lemma card_TB {s : ℕ} (hs : 5 ≤ s) : (TB s).card = 2*s - 1 := by
  unfold TB
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_range, Finset.card_image_of_injective _ (mul_left_injective₀ (by omega))]
    simp; omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_image, Finset.mem_Icc] at hb
    obtain ⟨q, ⟨h1, _⟩, rfl⟩ := hb
    have : 1 * s ≤ q * s := Nat.mul_le_mul_right s h1
    omega

lemma zero_mem_TB {s : ℕ} (hs : 5 ≤ s) : 0 ∈ TB s := (mem_TB hs).2 (memB_zero hs)

lemma card_TB_erase {s : ℕ} (hs : 5 ≤ s) : ((TB s).erase 0).card = 2*s - 2 := by
  rw [Finset.card_erase_of_mem (zero_mem_TB hs), card_TB hs]; omega


lemma mem_SS {s x : ℕ} : x ∈ SS s ↔ (x = 0 ∨ (2*(s*s) ≤ x ∧ x < 4*(s*s) ∧
  (memB s (x - 2*(s*s)) ∨ 3*(s*s) ≤ x ∧ x ≤ 4*(s*s) - 2)) ∨ 4*(s*s) ≤ x) := Iff.rfl

lemma add_mem_of_memB {s a : ℕ} (hs : 5 ≤ s) (h : memB s a) : 2*(s*s) + a ∈ SS s := by
  have := memB_le hs h
  rw [mem_SS]; right; left
  refine ⟨by omega, by omega, Or.inl ?_⟩
  simpa using h

lemma gap4 {s : ℕ} (hs : 5 ≤ s) : 4*(s*s) - 1 ∉ SS s := by
  have := sq_ge s hs
  rw [mem_SS]
  rintro (h | ⟨_, _, h | h⟩ | h)
  · omega
  · have := memB_le hs h; omega
  · omega
  · omega

lemma lt_of_not_mem {s x : ℕ} (h : x ∉ SS s) : x < 4*(s*s) := by
  by_contra h'; exact h (Or.inr (Or.inr (by omega)))

lemma isNS {s : ℕ} (hs : 5 ≤ s) : NumericalSemigroup (SS s) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · apply (Finset.range (4*(s*s))).finite_toSet.subset
    intro x hx
    simpa using lt_of_not_mem hx
  · intro x hx y hy
    rw [mem_SS] at hx hy
    rcases hx with rfl | hx | hx
    · rw [zero_add]; exact hy
    · rcases hy with rfl | hy | hy
      · simpa using (show x ∈ SS s from Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))
    · rcases hy with rfl | hy | hy
      · simpa using (show x ∈ SS s from Or.inr (Or.inr hx))
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))

lemma isLeaf {s : ℕ} (hs : 5 ≤ s) : Leaf (SS s) := by
  have hL := sq_ge s hs
  intro m hm hpos hg
  have h4 : 4*(s*s) ≤ m := by have := hg _ (gap4 hs); omega
  have h2L : 2*(s*s) ∈ SS s := by simpa using add_mem_of_memB hs (memB_zero hs)
  by_cases hA : 6*(s*s) ≤ m
  · refine ⟨2*(s*s), h2L, m - 2*(s*s), Or.inr (Or.inr (by omega)), by omega, by omega, by omega⟩
  by_cases hB : m = 6*(s*s) - 1
  · refine ⟨2*(s*s) + 1, add_mem_of_memB hs (memB_one hs), 4*(s*s) - 2,
      Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, le_refl _⟩⟩), by omega, by omega, by omega⟩
  by_cases hC : 5*(s*s) ≤ m
  · refine ⟨2*(s*s), h2L, m - 2*(s*s),
      Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩), by omega, by omega, by omega⟩
  -- d < L
  set d := m - 4*(s*s) with hd
  have hdL : d < s * s := by omega
  have hq : d / s < s := (Nat.div_lt_iff_lt_mul (by omega)).2 hdL
  have hr : d % s < s := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod' d s
  refine ⟨2*(s*s) + d / s * s, add_mem_of_memB hs (Or.inr ⟨d / s, hq, rfl⟩),
    2*(s*s) + d % s, add_mem_of_memB hs (Or.inl hr), by omega, by omega, by omega⟩

/-- the elements of `S` below `4L` -/
noncomputable def U (s : ℕ) : Finset ℕ :=
  (TB s).image (fun a => a + 2*(s*s)) ∪ Finset.Icc (3*(s*s)) (4*(s*s) - 2)

lemma card_U {s : ℕ} (hs : 5 ≤ s) : (U s).card = 2*s - 1 + (s*s - 1) := by
  have hL := sq_ge s hs
  unfold U
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective _),
    card_TB hs, Nat.card_Icc]
  · omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha
    simp only [Finset.mem_Icc] at hb
    obtain ⟨b, hb', rfl⟩ := ha
    have := memB_le hs ((mem_TB hs).1 hb')
    omega

lemma mem_U {s x : ℕ} (hs : 5 ≤ s) : x ∈ U s ↔ (x ≠ 0 ∧ x < 4*(s*s) ∧ x ∈ SS s) := by
  have hL := sq_ge s hs
  unfold U
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, mem_SS]
  constructor
  · rintro (⟨a, ha, rfl⟩ | h)
    · have hm := (mem_TB hs).1 ha
      have := memB_le hs hm
      refine ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, Or.inl ?_⟩)⟩
      simpa using hm
    · exact ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, Or.inr h⟩)⟩
  · rintro ⟨h0, h4, h | ⟨h1, h2, h3 | h3⟩ | h⟩
    · omega
    · exact Or.inl ⟨x - 2*(s*s), (mem_TB hs).2 h3, by omega⟩
    · exact Or.inr h3
    · omega

lemma filter_range {s : ℕ} (hs : 5 ≤ s) :
    (Finset.range (4*(s*s))).filter (· ∈ SS s) = insert 0 (U s) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, mem_U hs]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h0 : x = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h1, h2⟩
  · rintro (rfl | ⟨_, h1, h2⟩)
    · exact ⟨by have := sq_ge s hs; omega, Or.inl rfl⟩
    · exact ⟨h1, h2⟩

lemma genus_SS {s : ℕ} (hs : 5 ≤ s) : genus (SS s) = 3*(s*s) - 2*s + 1 := by
  have hL := sq_ge s hs
  have hc : (SS s)ᶜ = ↑((Finset.range (4*(s*s))).filter (fun x => ¬ (x ∈ SS s))) := by
    ext x
    simp only [Set.mem_compl_iff, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨lt_of_not_mem h, h⟩
    · intro h; exact h.2
  unfold genus
  rw [hc, Set.ncard_coe_finset]
  have := Finset.card_filter_add_card_filter_not (s := Finset.range (4*(s*s)))
    (fun x => x ∈ SS s)
  rw [filter_range hs, Finset.card_insert_of_notMem, card_U hs, Finset.card_range] at this
  · omega
  · intro h; exact ((mem_U hs).1 h).1 rfl


lemma memberInt_nat {S : Set ℕ} (x : ℕ) : memberInt S (x : ℤ) ↔ x ∈ S := by
  constructor
  · rintro ⟨n, hn, h⟩
    have : x = n := by exact_mod_cast h
    subst this; exact hn
  · intro h; exact ⟨x, h, rfl⟩

lemma one_not_mem {s : ℕ} (hs : 5 ≤ s) : 1 ∉ SS s := by
  have := sq_ge s hs
  rw [mem_SS]; omega

noncomputable def P (s : ℕ) : Finset ℕ :=
  (Finset.Ico (2*(s*s)) (4*(s*s))).filter (fun x => x ∉ SS s) ∪
  (Finset.Icc (s*s) (2*(s*s) - 2)).filter (fun z => ¬ memB s (2*(s*s) - 1 - z))

lemma pf_iff {s : ℕ} (hs : 5 ≤ s) (z : ℤ) :
    (¬ memberInt (SS s) z ∧ ∀ n ∈ SS s, 0 < n → memberInt (SS s) (z + (n : ℤ))) ↔
      z ∈ (P s).image (fun x : ℕ => (x : ℤ)) := by
  have hL := sq_ge s hs
  have h2L : 2*(s*s) ∈ SS s := by simpa using add_mem_of_memB hs (memB_zero hs)
  constructor
  · rintro ⟨hz1, hz2⟩
    rcases lt_or_ge z 0 with hneg | hnn
    · exfalso
      obtain ⟨k, hk, hk'⟩ := hz2 _ h2L (by omega)
      have hk0 : k = 0 := by
        rw [mem_SS] at hk; push_cast at hk'; omega
      subst hk0
      obtain ⟨k, hk, hk'⟩ := hz2 _ (add_mem_of_memB hs (memB_one hs)) (by omega)
      have : k = 1 := by push_cast at hk'; omega
      subst this
      exact one_not_mem hs hk
    · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [memberInt_nat] at hz1
      have hz2' : ∀ n ∈ SS s, 0 < n → x + n ∈ SS s := by
        intro n hn hn0
        have := hz2 n hn hn0
        rw [← Nat.cast_add, memberInt_nat] at this
        exact this
      have hx4 := lt_of_not_mem hz1
      simp only [Finset.mem_image, Nat.cast_inj, exists_eq_right, P, Finset.mem_union,
        Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      by_cases hx : 2*(s*s) ≤ x
      · exact Or.inl ⟨⟨hx, hx4⟩, hz1⟩
      right
      have hx0 : x ≠ 0 := by rintro rfl; exact hz1 (Or.inl rfl)
      have hxL : s*s ≤ x := by
        by_contra hlt
        have hn : 2*(s*s) + (2*(s*s) - 1 - x) ∈ SS s :=
          Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩)
        have := hz2' _ hn (by omega)
        apply gap4 hs
        convert this using 1; omega
      have h1 := hz2' _ h2L (by omega)
      rw [mem_SS] at h1
      have hx2 : x ≤ 2*(s*s) - 2 := by
        rcases h1 with h | ⟨_, _, h | h⟩ | h
        · omega
        · have := memB_le hs (show memB s x by simpa using h); omega
        · omega
        · omega
      refine ⟨⟨hxL, hx2⟩, fun hm => ?_⟩
      have := hz2' _ (add_mem_of_memB hs hm) (by omega)
      apply gap4 hs
      convert this using 1
      have := memB_le hs hm
      omega
  · intro hz
    simp only [Finset.mem_image, P, Finset.mem_union,
        Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [memberInt_nat]
    rcases hx with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · refine ⟨h3, fun n hn hn0 => ?_⟩
      rw [← Nat.cast_add, memberInt_nat]
      rw [mem_SS] at hn
      refine Or.inr (Or.inr ?_)
      omega
    · refine ⟨?_, fun n hn hn0 => ?_⟩
      · rw [mem_SS]; omega
      rw [← Nat.cast_add, memberInt_nat]
      rw [mem_SS] at hn
      rcases hn with h | ⟨h4, h5, h | h⟩ | h
      · omega
      · have hb := memB_le hs h
        by_cases hge : 2*(s*s) ≤ x + (n - 2*(s*s))
        · exact Or.inr (Or.inr (by omega))
        have hne : x + (n - 2*(s*s)) ≠ 2*(s*s) - 1 := by
          intro he
          apply h3
          have : n - 2*(s*s) = 2*(s*s) - 1 - x := by omega
          rw [← this]; exact h
        exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))


lemma card_P {s : ℕ} (hs : 5 ≤ s) : (P s).card = 2*(s*s) - 4*s + 3 := by
  have hL := sq_ge s hs
  have e1 : (Finset.Ico (2*(s*s)) (4*(s*s))).filter (fun x => x ∈ SS s) = U s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_U hs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h3' := h3
      rw [mem_SS] at h3'
      exact ⟨⟨by omega, h2⟩, h3⟩
  have e2 : (Finset.Icc (s*s) (2*(s*s) - 2)).filter (fun z => memB s (2*(s*s) - 1 - z)) =
      ((TB s).erase 0).image (fun b => 2*(s*s) - 1 - b) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_erase, mem_TB hs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨2*(s*s) - 1 - z, ⟨by omega, h3⟩, by omega⟩
    · rintro ⟨b, ⟨hb0, hb⟩, rfl⟩
      have := memB_le hs hb
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : 2 * (s * s) - 1 - (2 * (s * s) - 1 - b) = b := by omega
      rw [this]; exact hb
  have c1 := Finset.card_filter_add_card_filter_not (s := Finset.Ico (2*(s*s)) (4*(s*s)))
    (fun x => x ∈ SS s)
  have c2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc (s*s) (2*(s*s) - 2))
    (fun z => memB s (2*(s*s) - 1 - z))
  rw [e1, card_U hs, Nat.card_Ico] at c1
  rw [e2, Finset.card_image_of_injOn, card_TB_erase hs, Nat.card_Icc] at c2
  · unfold P
    rw [Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at ha hb
      omega
  · intro a ha b hb hab
    have h1 := memB_le hs ((mem_TB hs).1 (Finset.mem_of_mem_erase ha))
    have h2 := memB_le hs ((mem_TB hs).1 (Finset.mem_of_mem_erase hb))
    have hab' : 2*(s*s)-1-a = 2*(s*s)-1-b := hab
    omega

lemma type_SS {s : ℕ} (hs : 5 ≤ s) : semigroupType (SS s) = 2*(s*s) - 4*s + 3 := by
  unfold semigroupType
  have : {z : ℤ | ¬ memberInt (SS s) z ∧
      ∀ n ∈ SS s, 0 < n → memberInt (SS s) (z+(n : ℤ))} = ↑((P s).image (fun x : ℕ => (x : ℤ))) := by
    ext z
    rw [Finset.mem_coe, ← pf_iff hs z]
    rfl
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective, card_P hs]

lemma bound_lt (g : ℕ) (hg : 1 ≤ g) : 2 * proposedBound g < g := by
  unfold proposedBound
  simp only
  split_ifs <;> omega

end M148Aux

open M148Aux in
theorem solution (s : ℕ) (hs : 5 ≤ s) :
    ∃ S : Set ℕ, NumericalSemigroup S ∧ Leaf S ∧
      genus S = 3*s^2-2*s+1 ∧ semigroupType S = 2*s^2-4*s+3 ∧
      proposedBound (genus S) < semigroupType S := by
  refine ⟨SS s, isNS hs, isLeaf hs, ?_, ?_, ?_⟩
  · rw [genus_SS hs, sq]
  · rw [type_SS hs, sq]
  · rw [genus_SS hs, type_SS hs]
    have h1 := bound_lt (3*(s*s) - 2*s + 1) (by omega)
    have hL := sq_ge s hs
    have h3 : 6 * s ≤ s * s + 5 := by nlinarith
    omega
