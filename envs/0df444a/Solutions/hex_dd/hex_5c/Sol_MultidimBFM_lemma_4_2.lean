-- Prove2me | solution 1 for MultidimBFM.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:25.367362+00:00
-- url     : https://prove2.me/submissions/895884d9-3041-4cf4-a2a2-14fd26821fc0

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
open MultidimBFM

open Finset

private def flipSide {k : ℕ} (I : Finset (Fin k)) (w : Split k) : Split k :=
  fun i => if i ∈ I then !(w i) else w i

private theorem flipSide_twice {k : ℕ} (I : Finset (Fin k)) (w : Split k) :
    flipSide I (flipSide I w) = w := by
  funext i
  by_cases hi : i ∈ I <;> simp [flipSide, hi]

private theorem pack {k : ℕ} (A : Finset (Split k))
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      ∀ I : Finset (Fin k), I.card ≤ 1 →
      (∀ i, i ∉ I → a i = true ∨ b i = true ∨ c i = true ∨ d i = true) → False) :
    4 * A.card ≤ 2 ^ k := by
  classical
  let Cover (I : Finset (Fin k)) := ∃ a ∈ A, ∃ b ∈ A,
    ∀ i ∈ I, a i = true ∨ b i = true
  by_cases he : A.Nonempty
  · have hn : ¬ Cover univ := by
      rintro ⟨a, ha, b, hb, hab⟩
      exact h a ha b hb a ha b hb ∅ (by simp) fun i _ =>
        (hab i (mem_univ _)).imp_right Or.inl
    let D := univ.filter fun I => ¬ Cover I
    obtain ⟨I, hi, hm⟩ := exists_min_image D card ⟨univ, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have hi' := (mem_filter.mp hi).2
    obtain ⟨i, hit⟩ : I.Nonempty := by
      by_contra! hem
      obtain ⟨a, ha⟩ := he
      exact hi' ⟨a, ha, a, ha, by simp [hem]⟩
    have her : Cover (I.erase i) := by
      by_contra hc
      exact (card_erase_lt_of_mem hit).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
    obtain ⟨a, ha, b, hb, hab⟩ := her
    have hco : ¬ Cover (univ \ I) := by
      rintro ⟨c, hc, d, hd, hcd⟩
      apply h a ha b hb c hc d hd {i} (by simp)
      intro j hj
      by_cases hjI : j ∈ I
      · exact (hab j (mem_erase.mpr ⟨by simpa using hj, hjI⟩)).imp_right Or.inl
      · exact Or.inr (Or.inr (hcd j (mem_sdiff.mpr ⟨mem_univ _, hjI⟩)))
    let E := A ∪ A.image (flipSide I)
    have hdis : Disjoint A (A.image (flipSide I)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact hi' ⟨flipSide I y, hx, y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hin (x : Split k) (hx : x ∈ E) : ∃ y ∈ A, ∀ j ∉ I, x j = y j := by
      rcases mem_union.mp hx with h1 | h2
      · exact ⟨x, h1, fun _ _ => rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
        exact ⟨y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hdis' : Disjoint E (E.image (flipSide univ)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      obtain ⟨z, hz, hz'⟩ := hin _ hx
      obtain ⟨t, ht, ht'⟩ := hin _ hy
      apply hco
      refine ⟨z, hz, t, ht, ?_⟩
      intro j hj
      have hj' := (mem_sdiff.mp hj).2
      rw [← hz' j hj', ← ht' j hj']
      simp [flipSide]
    have hcount := card_le_univ (E ∪ E.image (flipSide univ))
    have hcard (F : Finset (Split k)) (J : Finset (Fin k)) : (F.image (flipSide J)).card = F.card :=
      card_image_of_injective _ (Function.LeftInverse.injective (flipSide_twice J))
    rw [card_union_of_disjoint hdis', hcard, show E.card = A.card + A.card from
      (card_union_of_disjoint hdis).trans (by rw [hcard])] at hcount
    simpa [Split, Fintype.card_fun, show 4 * A.card = A.card + A.card + (A.card + A.card) by omega] using hcount
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem countGood {k : ℕ} (P : Split k → Prop) [DecidablePred P]
    (h : 4 * (univ.filter (fun w => ¬ P w)).card ≤ 2 ^ k) :
    1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) := by
  classical
  let A := univ.filter (fun w => ¬ P w)
  let D := univ.filter (fun w => P w ∧ P (flipSide univ w))
  have hs : (univ : Finset (Split k)) ⊆ D ∪ (A ∪ A.image (flipSide univ)) := by
    intro w _
    by_cases hp : P w
    · by_cases hq : P (flipSide univ w)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp, hq⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨flipSide univ w, mem_filter.mpr ⟨mem_univ _, hq⟩, flipSide_twice _ _⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  have hu := card_union_le A (A.image (flipSide univ))
  have he : (A.image (flipSide univ)).card ≤ A.card := card_image_le
  have htot : (univ : Finset (Split k)).card = 2 ^ k := by simp [Split, Fintype.card_fun]
  rw [htot] at hn
  change 4 * A.card ≤ _ at h
  have ht : 2 ^ k ≤ 2 * D.card := by omega
  unfold splitProb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
  have h' : (2 : ℝ) ^ k ≤ 2 * (D.card : ℝ) := by exact_mod_cast ht
  rw [filter_congr_decidable univ (fun w => P w ∧ P (flipSide univ w)) _]
  change 1 / 2 * (2 : ℝ) ^ k ≤ D.card
  linarith

private theorem orient {k : ℕ} (P Q : Split k → Prop)
    (h : 1 / 2 ≤ splitProb P) (hs : ∀ w, P w → Q w ∨ Q (flipSide univ w)) :
    1 / 4 ≤ splitProb Q := by
  classical
  let A := univ.filter P
  let D := univ.filter Q
  have hs' : A ⊆ D ∪ D.image (flipSide univ) := by
    intro w hw
    rcases hs w (mem_filter.mp hw).2 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨flipSide univ w, mem_filter.mpr ⟨mem_univ _, h2⟩, flipSide_twice _ _⟩)
  have hcard : A.card ≤ D.card + D.card := (card_le_card hs').trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hh : (A.card : ℝ) ≤ D.card + (D.card : ℝ) := by exact_mod_cast hcard
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  change 1 / 2 ≤ (A.card : ℝ) / 2 ^ k at h
  change 1 / 4 ≤ (D.card : ℝ) / 2 ^ k
  rw [le_div_iff₀ hp] at h ⊢
  linarith

private def miss {k : ℕ} (w : Split k) := univ.filter (fun i => w i = false)

private theorem memMiss {k : ℕ} (w : Split k) (i) : i ∈ miss w ↔ w i = false := by simp [miss]

private def Avoid {k : ℕ} (A : Finset (Split k)) (D : Finset (Fin k)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ i, D ∩ (miss a ∩ miss b) ≠ {i}

private theorem expandHalf {k : ℕ} (D : Finset (Fin k)) (hd : D.Nonempty)
    (A : Finset (Split k)) (h : Avoid A D) :
    ∃ E : Finset (Split k), E.card = 2 * A.card ∧ ∀ w ∈ E, ∃ a ∈ A, ∀ j ∉ D, w j = a j := by
  classical
  induction D using Finset.induction_on generalizing A with
  | empty => simp at hd
  | @insert i D hi ih =>
    have zero (a : Split k) (ha : a ∈ A) (haz : a i = false) : flipSide D a ∉ A := by
      intro hb
      apply h a ha _ hb i
      ext j
      by_cases he : j = i
      · subst j; simp [memMiss, flipSide, hi, haz]
      · by_cases hj : j ∈ D
        · simp [memMiss, flipSide, hj, he]
        · simp [hj, he]
    have hcard (B : Finset (Split k)) (J : Finset (Fin k)) :
        (B.image (flipSide J)).card = B.card :=
      card_image_of_injective _ (Function.LeftInverse.injective (flipSide_twice J))
    by_cases hn : D.Nonempty
    · let L := A.filter fun a => a i = false
      let R := A.filter fun a => ¬ a i = false
      have hR : Avoid R D := by
        intro a ha b hb j hbad
        have hna := (mem_filter.mp ha).2
        apply h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 j
        rw [← hbad]
        ext x
        by_cases hx : x = i
        · subst x; simp [hi, memMiss, hna]
        · simp [hx]
      obtain ⟨E, he, hag⟩ := ih hn R hR
      let F := L ∪ L.image (flipSide D)
      have hF : Disjoint L (L.image (flipSide D)) := by
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
        exact zero b (mem_filter.mp hb').1 (mem_filter.mp hb').2 (mem_filter.mp ha).1
      have hf (w) (hw : w ∈ F) : ∃ a ∈ L, ∀ j ∉ D, w j = a j := by
        rcases mem_union.mp hw with hl | hr
        · exact ⟨w, hl, fun _ _ => rfl⟩
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
          exact ⟨a, ha, by intro j hj; simp [flipSide, hj]⟩
      have hdis : Disjoint F E := by
        apply disjoint_left.mpr
        intro w hw hw'
        obtain ⟨a, ha, hwa⟩ := hf w hw
        obtain ⟨b, hb, hwb⟩ := hag w hw'
        exact (mem_filter.mp hb).2 ((hwb i hi).symm.trans ((hwa i hi).trans (mem_filter.mp ha).2))
      refine ⟨F ∪ E, ?_, ?_⟩
      · have hc : L.card + R.card = A.card := card_filter_add_card_filter_not _
        rw [card_union_of_disjoint hdis, he, show F.card = L.card + L.card from
          (card_union_of_disjoint hF).trans (by rw [hcard])]
        omega
      · intro w hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨a, ha, heq⟩ := hf w hw
          exact ⟨a, (mem_filter.mp ha).1, fun j hj => heq j (fun h => hj (mem_insert_of_mem h))⟩
        · obtain ⟨a, ha, heq⟩ := hag w hw
          exact ⟨a, (mem_filter.mp ha).1, fun j hj => heq j (fun h => hj (mem_insert_of_mem h))⟩
    · have hem := not_nonempty_iff_eq_empty.mp hn
      subst D
      have ht (a) (ha : a ∈ A) : a i = true := by
        by_contra! h'
        have hf : a i = false := by simpa using h'
        apply h a ha a ha i
        simp [memMiss, hf]
      have hdis : Disjoint A (A.image (flipSide {i})) := by
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
        have hh := ht _ ha
        simp [flipSide, ht b hb'] at hh
      refine ⟨A ∪ A.image (flipSide {i}), ?_, ?_⟩
      · rw [card_union_of_disjoint hdis, hcard, two_mul]
      · intro w hw
        rcases mem_union.mp hw with ha | hb
        · exact ⟨w, ha, fun _ _ => rfl⟩
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          exact ⟨a, ha, by intro j hj; simp at hj; simp [flipSide, hj]⟩

private theorem expandQuarter {k : ℕ} (A : Finset (Split k))
    (hne : ∀ a ∈ A, (miss a).Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ A, Avoid A (miss a ∩ miss b)) : 4 * A.card ≤ 2 ^ k := by
  classical
  have blocks (D E : Finset (Fin k)) (hd : D.Nonempty) (he : E.Nonempty)
      (hdis : Disjoint D E) (hD : Avoid A D) (hE : Avoid A E) : 4 * A.card ≤ 2 ^ k := by
    obtain ⟨B, hb, hap⟩ := expandHalf D hd A hD
    have hB : Avoid B E := by
      intro a ha b hb' i hi
      obtain ⟨x, hx, hx'⟩ := hap a ha
      obtain ⟨y, hy, hy'⟩ := hap b hb'
      apply hE x hx y hy i
      rw [← hi]
      ext j
      by_cases hj : j ∈ E
      · have hn : j ∉ D := fun h' => disjoint_left.mp hdis h' hj
        simp [memMiss, hx' j hn, hy' j hn]
      · simp [hj]
    obtain ⟨C, hc, _⟩ := expandHalf E he B hB
    have hcount := card_le_univ C
    rw [hc, hb] at hcount
    have ht : Fintype.card (Split k) = 2 ^ k := by simp [Split]
    rw [ht] at hcount
    omega
  by_cases hp : ∃ a ∈ A, ∃ b ∈ A, Disjoint (miss a) (miss b)
  · obtain ⟨a, ha, b, hb, hd⟩ := hp
    exact blocks (miss a) (miss b) (hne a ha) (hne b hb) hd
      (by simpa only [inter_self] using h a ha a ha)
      (by simpa only [inter_self] using h b hb b hb)
  have pair (a) (ha : a ∈ A) (b) (hb : b ∈ A) : (miss a ∩ miss b).Nonempty := by
    exact not_disjoint_iff_nonempty_inter.mp (fun hd => hp ⟨a, ha, b, hb, hd⟩)
  by_cases hf : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, Disjoint (miss a ∩ miss b) (miss c ∩ miss d)
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hh⟩ := hf
    exact blocks _ _ (pair a ha b hb) (pair c hc d hd) hh (h a ha b hb) (h c hc d hd)
  apply pack
  intro a ha b hb c hc d hd I hi hcover
  have hdis : ¬ Disjoint (miss a ∩ miss b) (miss c ∩ miss d) :=
    fun hd' => hf ⟨a, ha, b, hb, c, hc, d, hd, hd'⟩
  obtain ⟨i, hit⟩ := not_disjoint_iff_nonempty_inter.mp hdis
  have hin (j) (hj : j ∈ (miss a ∩ miss b) ∩ (miss c ∩ miss d)) : j ∈ I := by
    simp only [mem_inter, memMiss] at hj
    by_contra hn
    have hx := hcover j hn
    simp [hj.1.1, hj.1.2, hj.2.1, hj.2.2] at hx
  apply h a ha b hb c hc d hd i
  ext j
  rw [mem_singleton]
  exact ⟨fun hj => card_le_one.mp hi j (hin j hj) i (hin i hit), fun he => he.symm ▸ hit⟩

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (S : Finset (Fin n)) :
    1 / 2 ≤ splitProb (fun ω => vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω)) ∧
      1 / 4 ≤ splitProb (fun ω => g S / 2 ≤ g (S ∩ U2 owner ω) ∧
        g (S ∩ U1 owner ω) ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω)) := by
  classical
  let z := vMinusOne owner g S / 4
  let T := fun w => S ∩ U2 owner w
  let P := fun w => z ≤ g (T w) ∨ miss w = ∅
  have hpack : 1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) := by
    apply countGood
    apply expandQuarter
    · intro a ha
      exact nonempty_iff_ne_empty.mpr fun he => (mem_filter.mp ha).2 (.inr he)
    intro a ha b hb c hc d hd i he
    have heq : S \ G owner i = (T a ∪ T b) ∪ (T c ∪ T d) := by
      ext e
      have h := Finset.ext_iff.mp he (owner e)
      simp only [mem_inter, mem_singleton, memMiss] at h
      simp only [mem_sdiff, G, mem_filter, mem_univ, true_and, T, mem_inter, U2, mem_union]
      grind
    have hn : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ _⟩
    have hbound : vMinusOne owner g S ≤ g (S \ G owner i) := by
      rw [vMinusOne, fmin, dif_pos hn]
      exact inf'_le _ (mem_univ i)
    rw [heq] at hbound
    have hh := hbound.trans ((hsub _ _).trans (add_le_add (hsub _ _) (hsub _ _)))
    have low (w : Split k) (hw : w ∈ univ.filter (fun w => ¬ P w)) :
        g (T w) < vMinusOne owner g S / 4 := lt_of_not_ge fun h => (mem_filter.mp hw).2 (.inl h)
    linarith only [hh, low a ha, low b hb, low c hc, low d hd]
  have hboth (a) (ha : P a) (hb : P (flipSide univ a)) : z ≤ g (T a) := by
    rcases ha with h | h
    · exact h
    · have ht (i) : a i = true := by
        have hn : i ∉ miss a := by rw [h]; simp
        simpa [memMiss] using hn
      have hem : T (flipSide univ a) = ∅ := by
        ext e; simp [T, U2, flipSide, ht]
      rcases hb with hb | hb
      · rw [hem, hg0] at hb; exact hb.trans (hgnn _)
      · have hx : (⟨0, hk⟩ : Fin k) ∈ miss (flipSide univ a) := by simp [memMiss, flipSide, ht]
        rw [hb] at hx; exact (notMem_empty _ hx).elim
  have h1 (w : Split k) : U1 owner (flipSide univ w) = U2 owner w := by ext e; simp [U1, U2, flipSide]
  have h2 (w : Split k) : U2 owner (flipSide univ w) = U1 owner w := by ext e; simp [U1, U2, flipSide]
  have hg : 1 / 2 ≤ splitProb (fun w => z ≤ g (S ∩ U2 owner w) ∧ z ≤ g (S ∩ U1 owner w)) := by
    refine hpack.trans ?_
    unfold splitProb
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    rw [filter_congr_decidable univ (fun w => P w ∧ P (flipSide univ w)) _,
      filter_congr_decidable univ (fun w => z ≤ g (S ∩ U2 owner w) ∧ z ≤ g (S ∩ U1 owner w)) _]
    apply card_le_card
    intro w hw
    obtain ⟨_, ha, hb⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _, hboth w ha hb, ?_⟩
    have h := hboth _ hb (by rw [flipSide_twice]; exact ha)
    simpa only [T, h2] using h
  refine ⟨hg, orient _ _ hg ?_⟩
  intro w hw
  have heq : S ∩ U1 owner w ∪ S ∩ U2 owner w = S := by
    rw [← inter_union_distrib_left]
    have h : U1 owner w ∪ U2 owner w = univ := by ext e; simp [U1, U2]
    rw [h, inter_univ]
  have hh := hsub (S ∩ U1 owner w) (S ∩ U2 owner w)
  rw [heq] at hh
  rcases le_total (g (S ∩ U1 owner w)) (g (S ∩ U2 owner w)) with h | h
  · exact .inl ⟨by linarith, h, hw⟩
  · right
    rw [h1, h2]
    exact ⟨by linarith, h, hw.2, hw.1⟩
