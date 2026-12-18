-- Prove2me | solution 1 for DisjointSubsys.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:36:33.537724+00:00
-- url     : https://prove2.me/submissions/c7507d1f-ff2c-43e8-8892-da87a8e347d1

import Mathlib
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams

noncomputable section

open DisjointSubsys

namespace P1Aux

open Finset

variable {n : ℕ}

/-- Non-crossing perfect matchings of a point set `P`. -/
structure NCPM (P : Finset (Fin n)) (M : Finset (Fin n × Fin n)) : Prop where
  lt : ∀ c ∈ M, c.1 < c.2
  memP : ∀ c ∈ M, c.1 ∈ P ∧ c.2 ∈ P
  disj : ∀ c ∈ M, ∀ c' ∈ M, c ≠ c' → c.1 ≠ c'.1 ∧ c.1 ≠ c'.2 ∧ c.2 ≠ c'.1 ∧ c.2 ≠ c'.2
  nc : ∀ c ∈ M, ∀ c' ∈ M, ¬ (c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2)
  cover : ∀ p ∈ P, ∃ c ∈ M, c.1 = p ∨ c.2 = p

def lefts (M : Finset (Fin n × Fin n)) : Finset (Fin n) := M.image Prod.fst

lemma fst_inj {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) {c c' : Fin n × Fin n}
    (hc : c ∈ M) (hc' : c' ∈ M) (he : c.1 = c'.1) : c = c' := by
  by_contra hne
  exact (h.disj c hc c' hc' hne).1 he

lemma snd_inj {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) {c c' : Fin n × Fin n}
    (hc : c ∈ M) (hc' : c' ∈ M) (he : c.2 = c'.2) : c = c' := by
  by_contra hne
  exact (h.disj c hc c' hc' hne).2.2.2 he

lemma fst_ne_snd {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) {c c' : Fin n × Fin n}
    (hc : c ∈ M) (hc' : c' ∈ M) : c.1 ≠ c'.2 := by
  by_cases hcc : c = c'
  · subst hcc; exact (h.lt c hc).ne
  · exact (h.disj c hc c' hc' hcc).2.1

lemma inner_chord {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) (hne : M.Nonempty) :
    ∃ c ∈ M, ∀ p ∈ P, ¬ (c.1 < p ∧ p < c.2) := by
  obtain ⟨c, hc, hmin⟩ := M.exists_min_image (fun c => (c.2 : ℕ) - c.1) hne
  refine ⟨c, hc, fun p hp ⟨h1, h2⟩ => ?_⟩
  obtain ⟨c', hc', hp'⟩ := h.cover p hp
  have hlt := h.lt c hc
  have hlt' := h.lt c' hc'
  have hmin' := hmin c' hc'
  rw [Fin.lt_def] at hlt hlt' h1 h2
  rcases hp' with hp' | hp'
  · have hne' : c ≠ c' := by
      rintro rfl; rw [← hp'] at h1; exact lt_irrefl _ h1
    have hd := h.disj c hc c' hc' hne'
    have h3 : c'.2 < c.2 := by
      rcases lt_trichotomy c'.2 c.2 with h3 | h3 | h3
      · exact h3
      · exact absurd h3.symm hd.2.2.2
      · exact absurd ⟨by rw [hp', Fin.lt_def]; exact h1,
          by rw [hp', Fin.lt_def]; exact h2, h3⟩ (h.nc c hc c' hc')
    rw [Fin.lt_def] at h3
    rw [← hp'] at h1
    omega
  · have hne' : c ≠ c' := by
      rintro rfl; rw [← hp'] at h2; exact lt_irrefl _ h2
    have hd := h.disj c hc c' hc' hne'
    have h3 : c.1 < c'.1 := by
      rcases lt_trichotomy c'.1 c.1 with h3 | h3 | h3
      · exact absurd ⟨h3, by rw [hp', Fin.lt_def]; exact h1,
          by rw [hp', Fin.lt_def]; exact h2⟩ (h.nc c' hc' c hc)
      · exact absurd h3.symm hd.1
      · exact h3
    rw [Fin.lt_def] at h3
    rw [← hp'] at h2
    omega

lemma ncpm_erase {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) {c : Fin n × Fin n}
    (hc : c ∈ M) : NCPM ((P.erase c.1).erase c.2) (M.erase c) where
  lt c' hc' := h.lt c' (mem_of_mem_erase hc')
  memP c' hc' := by
    have hne := ne_of_mem_erase hc'
    have hm := mem_of_mem_erase hc'
    have hd := h.disj c' hm c hc hne
    obtain ⟨h1, h2⟩ := h.memP c' hm
    exact ⟨mem_erase.mpr ⟨hd.2.1, mem_erase.mpr ⟨hd.1, h1⟩⟩,
      mem_erase.mpr ⟨hd.2.2.2, mem_erase.mpr ⟨hd.2.2.1, h2⟩⟩⟩
  disj c₁ h₁ c₂ h₂ hne := h.disj c₁ (mem_of_mem_erase h₁) c₂ (mem_of_mem_erase h₂) hne
  nc c₁ h₁ c₂ h₂ := h.nc c₁ (mem_of_mem_erase h₁) c₂ (mem_of_mem_erase h₂)
  cover p hp := by
    have hp2 := mem_erase.mp hp
    have hp1 := mem_erase.mp hp2.2
    obtain ⟨c', hc', hpc⟩ := h.cover p hp1.2
    refine ⟨c', mem_erase.mpr ⟨?_, hc'⟩, hpc⟩
    rintro rfl
    rcases hpc with hpc | hpc
    · exact hp1.1 hpc.symm
    · exact hp2.1 hpc.symm

lemma lefts_erase {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) {c : Fin n × Fin n}
    (hc : c ∈ M) : lefts (M.erase c) = (lefts M).erase c.1 := by
  ext p
  simp only [lefts, mem_image, mem_erase]
  constructor
  · rintro ⟨c', ⟨hne, hc'⟩, rfl⟩
    exact ⟨fun he => hne (fst_inj h hc' hc he), c', hc', rfl⟩
  · rintro ⟨hp, c', hc', rfl⟩
    refine ⟨c', ⟨?_, hc'⟩, rfl⟩
    rintro rfl
    exact hp rfl

lemma uniq_aux : ∀ (k : ℕ) (P : Finset (Fin n)) (M M' : Finset (Fin n × Fin n)), M.card = k →
    NCPM P M → NCPM P M' → lefts M = lefts M' → M = M' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P M M' hk h h' hl
  rcases M.eq_empty_or_nonempty with hM | hM
  · have hP : P = ∅ := by
      ext p
      simp only [notMem_empty, iff_false]
      intro hp
      obtain ⟨c, hc, _⟩ := h.cover p hp
      rw [hM] at hc
      exact notMem_empty _ hc
    rw [hM]
    symm
    ext c
    simp only [notMem_empty, iff_false]
    intro hc
    have := (h'.memP c hc).1
    rw [hP] at this
    exact notMem_empty _ this
  · obtain ⟨c, hc, hin⟩ := inner_chord h hM
    have hcM' : c ∈ M' := by
      have ha : c.1 ∈ lefts M' := by rw [← hl]; exact mem_image_of_mem _ hc
      obtain ⟨c'', hc'', hc''1⟩ := mem_image.mp ha
      obtain ⟨c', hc', hb⟩ := h'.cover c.2 (h.memP c hc).2
      rcases hb with hb | hb
      · exfalso
        have : c.2 ∈ lefts M := by rw [hl]; rw [← hb]; exact mem_image_of_mem _ hc'
        obtain ⟨d, hd, hd1⟩ := mem_image.mp this
        exact fst_ne_snd h hd hc hd1
      · by_cases he : c'.1 = c.1
        · have : c' = c := Prod.ext he hb
          rw [← this]; exact hc'
        · exfalso
          have hlt' := h'.lt c' hc'
          have hlt := h.lt c hc
          have hlt'' := h'.lt c'' hc''
          have h1 : c'.1 < c.1 := by
            rcases lt_trichotomy c'.1 c.1 with h3 | h3 | h3
            · exact h3
            · exact absurd h3 he
            · exact absurd ⟨h3, by rw [← hb]; exact hlt'⟩ (hin c'.1 (h'.memP c' hc').1)
          have hne'' : c'' ≠ c' := by
            intro heq; rw [heq] at hc''1; exact he hc''1
          have hx : c''.2 ≠ c.2 := by
            rw [← hb]; exact (h'.disj c'' hc'' c' hc' hne'').2.2.2
          have h2 : c.2 < c''.2 := by
            rcases lt_trichotomy c''.2 c.2 with h3 | h3 | h3
            · exact absurd ⟨by rw [← hc''1]; exact hlt'', h3⟩ (hin c''.2 (h'.memP c'' hc'').2)
            · exact absurd h3 hx
            · exact h3
          exact h'.nc c' hc' c'' hc'' ⟨by rw [hc''1]; exact h1, by rw [hc''1, hb]; exact hlt,
            by rw [hb]; exact h2⟩
    have hk' : (M.erase c).card < k := by
      rw [card_erase_of_mem hc, ← hk]
      exact Nat.sub_lt (card_pos.mpr hM) one_pos
    have := ih _ hk' _ (M.erase c) (M'.erase c) rfl (ncpm_erase h hc) (ncpm_erase h' hcM')
      (by rw [lefts_erase h hc, lefts_erase h' hcM', hl])
    calc M = insert c (M.erase c) := (insert_erase hc).symm
      _ = insert c (M'.erase c) := by rw [this]
      _ = M' := insert_erase hcM'

lemma uniq {P : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} (h : NCPM P M) (h' : NCPM P M')
    (hl : lefts M = lefts M') : M = M' := uniq_aux _ P M M' rfl h h' hl


lemma exists_aux : ∀ (k : ℕ) (P L : Finset (Fin n)), P.card = k → L ⊆ P → 2 * L.card = P.card →
    (∀ q, ((P \ L).filter (· ≤ q)).card ≤ (L.filter (· ≤ q)).card) →
    ∃ M : Finset (Fin n × Fin n), NCPM P M ∧ lefts M = L := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P L hk hLP hcard hbal
  rcases L.eq_empty_or_nonempty with hL | hL
  · have hP : P = ∅ := by
      rw [hL, card_empty, mul_zero] at hcard
      exact card_eq_zero.mp hcard.symm
    refine ⟨∅, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · intro p hp; rw [hP] at hp; exact absurd hp (notMem_empty _)
    · rw [hL]; rfl
  · have hPL : (P \ L).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hLP]
      have := card_pos.mpr hL
      omega
    set b := (P \ L).min' hPL with hb
    have hbmem : b ∈ P \ L := min'_mem _ _
    have hbP : b ∈ P := (mem_sdiff.mp hbmem).1
    have hbL : b ∉ L := (mem_sdiff.mp hbmem).2
    have hbmin : ∀ x ∈ P \ L, b ≤ x := fun x hx => min'_le _ _ hx
    -- some left point before `b`
    have hexl : (P.filter (· < b)).Nonempty := by
      have h1 := hbal b
      have h2 : 0 < ((P \ L).filter (· ≤ b)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbmem, le_rfl⟩⟩
      obtain ⟨l, hl⟩ := card_pos.mp (lt_of_lt_of_le h2 h1)
      obtain ⟨hlL, hlb⟩ := mem_filter.mp hl
      refine ⟨l, mem_filter.mpr ⟨hLP hlL, lt_of_le_of_ne hlb ?_⟩⟩
      rintro rfl; exact hbL hlL
    set a := (P.filter (· < b)).max' hexl with ha
    have hamem : a ∈ P.filter (· < b) := max'_mem _ _
    have haP : a ∈ P := (mem_filter.mp hamem).1
    have hab : a < b := (mem_filter.mp hamem).2
    have haL : a ∈ L := by
      by_contra hna
      have := hbmin a (mem_sdiff.mpr ⟨haP, hna⟩)
      exact absurd hab (not_lt.mpr this)
    have hgap : ∀ p ∈ P, ¬ (a < p ∧ p < b) := by
      rintro p hp ⟨h1, h2⟩
      have hpf : p ∈ P.filter (· < b) := mem_filter.mpr ⟨hp, h2⟩
      have := le_max' (P.filter (· < b)) p hpf
      rw [← ha] at this
      exact absurd h1 (not_lt.mpr this)
    set P' := (P.erase a).erase b with hP'
    set L' := L.erase a with hL'
    have hcardP' : P'.card = P.card - 2 := by
      rw [hP', card_erase_of_mem (mem_erase.mpr ⟨hab.ne', hbP⟩), card_erase_of_mem haP]
      omega
    have hcardL' : L'.card = L.card - 1 := card_erase_of_mem haL
    have hLpos := card_pos.mpr hL
    have hL'P' : L' ⊆ P' := by
      intro x hx
      obtain ⟨hxa, hxL⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hxa, hLP hxL⟩⟩
      rintro rfl; exact hbL hxL
    have hsd : P' \ L' = (P \ L).erase b := by
      ext x
      simp only [hP', hL', mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨hxb, hxa, hxP⟩, hn⟩
        exact ⟨hxb, hxP, fun hxL => hn ⟨hxa, hxL⟩⟩
      · rintro ⟨hxb, hxP, hxL⟩
        exact ⟨⟨hxb, fun hxa => hxL (hxa ▸ haL), hxP⟩, fun h => hxL h.2⟩
    have hbal' : ∀ q, ((P' \ L').filter (· ≤ q)).card ≤ (L'.filter (· ≤ q)).card := by
      intro q
      rw [hsd]
      by_cases hq : b ≤ q
      · have e1 : ((P \ L).erase b).filter (· ≤ q) = ((P \ L).filter (· ≤ q)).erase b := by
          ext x; simp only [mem_filter, mem_erase]; tauto
        have e2 : L'.filter (· ≤ q) = (L.filter (· ≤ q)).erase a := by
          ext x; simp only [hL', mem_filter, mem_erase]; tauto
        have haq : a ≤ q := le_of_lt (lt_of_lt_of_le hab hq)
        have hbf : b ∈ (P \ L).filter (· ≤ q) := mem_filter.mpr ⟨hbmem, hq⟩
        have haf : a ∈ L.filter (· ≤ q) := mem_filter.mpr ⟨haL, haq⟩
        rw [e1, e2, card_erase_of_mem hbf, card_erase_of_mem haf]
        have := hbal q
        omega
      · push Not at hq
        have : ((P \ L).erase b).filter (· ≤ q) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hxq
          have hx' := (mem_erase.mp hx).2
          have := hbmin x hx'
          exact absurd (lt_of_le_of_lt hxq hq) (not_lt.mpr this)
        rw [this, card_empty]
        exact Nat.zero_le _
    have hlt : P'.card < k := by
      rw [hcardP', ← hk]
      have : 0 < P.card := card_pos.mpr ⟨a, haP⟩
      omega
    obtain ⟨M', hM', hlM'⟩ := ih _ hlt P' L' rfl hL'P' (by rw [hcardP', hcardL']; omega) hbal'
    have haP' : a ∉ P' := by simp [hP']
    have hbP' : b ∉ P' := by simp [hP']
    have hP'P : ∀ x ∈ P', x ∈ P := fun x hx => mem_of_mem_erase (mem_of_mem_erase hx)
    have hnot : (a, b) ∉ M' := fun hmem => haP' (hM'.memP _ hmem).1
    refine ⟨insert (a, b) M', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hab
      · exact hM'.lt c hc
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact ⟨haP, hbP⟩
      · exact ⟨hP'P _ (hM'.memP c hc).1, hP'P _ (hM'.memP c hc).2⟩
    · intro c hc c' hc' hne
      rcases mem_insert.mp hc with rfl | hc <;> rcases mem_insert.mp hc' with rfl | hc'
      · exact absurd rfl hne
      · have h1 := (hM'.memP c' hc').1
        have h2 := (hM'.memP c' hc').2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; have he' : a = c'.1 := he; rw [← he'] at h1; exact haP' h1
        · intro he; have he' : a = c'.2 := he; rw [← he'] at h2; exact haP' h2
        · intro he; have he' : b = c'.1 := he; rw [← he'] at h1; exact hbP' h1
        · intro he; have he' : b = c'.2 := he; rw [← he'] at h2; exact hbP' h2
      · have h1 := (hM'.memP c hc).1
        have h2 := (hM'.memP c hc).2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; have he' : c.1 = a := he; rw [he'] at h1; exact haP' h1
        · intro he; have he' : c.1 = b := he; rw [he'] at h1; exact hbP' h1
        · intro he; have he' : c.2 = a := he; rw [he'] at h2; exact haP' h2
        · intro he; have he' : c.2 = b := he; rw [he'] at h2; exact hbP' h2
      · exact hM'.disj c hc c' hc' hne
    · intro c hc c' hc'
      rcases mem_insert.mp hc with rfl | hc <;> rcases mem_insert.mp hc' with rfl | hc'
      · rintro ⟨h1, -⟩; exact lt_irrefl _ h1
      · rintro ⟨h1, h2, -⟩
        exact hgap _ (hP'P _ (hM'.memP c' hc').1) ⟨h1, h2⟩
      · rintro ⟨-, h2, h3⟩
        exact hgap _ (hP'P _ (hM'.memP c hc).2) ⟨h2, h3⟩
      · exact hM'.nc c hc c' hc'
    · intro p hp
      by_cases hpa : p = a
      · exact ⟨(a, b), mem_insert_self _ _, Or.inl hpa.symm⟩
      by_cases hpb : p = b
      · exact ⟨(a, b), mem_insert_self _ _, Or.inr hpb.symm⟩
      obtain ⟨c, hc, hpc⟩ := hM'.cover p (mem_erase.mpr ⟨hpb, mem_erase.mpr ⟨hpa, hp⟩⟩)
      exact ⟨c, mem_insert_of_mem hc, hpc⟩
    · rw [lefts, image_insert, ← lefts, hlM', hL', insert_erase haL]

lemma exists_ncpm {P L : Finset (Fin n)} (hLP : L ⊆ P) (hcard : 2 * L.card = P.card)
    (hbal : ∀ q, ((P \ L).filter (· ≤ q)).card ≤ (L.filter (· ≤ q)).card) :
    ∃ M : Finset (Fin n × Fin n), NCPM P M ∧ lefts M = L :=
  exists_aux _ P L rfl hLP hcard hbal


def rights (M : Finset (Fin n × Fin n)) : Finset (Fin n) := M.image Prod.snd

lemma card_lefts {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) :
    (lefts M).card = M.card :=
  card_image_of_injOn (fun c hc c' hc' he => fst_inj h hc hc' he)

lemma card_rights {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) :
    (rights M).card = M.card :=
  card_image_of_injOn (fun c hc c' hc' he => snd_inj h hc hc' he)

lemma sdiff_lefts {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) :
    P \ lefts M = rights M := by
  ext p
  simp only [mem_sdiff, lefts, rights, mem_image]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨c, hc, hpc⟩ := h.cover p hp
    rcases hpc with hpc | hpc
    · exact absurd ⟨c, hc, hpc⟩ hn
    · exact ⟨c, hc, hpc⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(h.memP c hc).2, ?_⟩
    rintro ⟨c', hc', he⟩
    exact fst_ne_snd h hc' hc he

lemma lefts_sub {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) : lefts M ⊆ P := by
  intro p hp
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
  exact (h.memP c hc).1

lemma card_P {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) :
    P.card = 2 * M.card := by
  have h1 := card_sdiff_add_card_inter P (lefts M)
  rw [sdiff_lefts h, card_rights h, inter_eq_right.mpr (lefts_sub h), card_lefts h] at h1
  omega

lemma ballot_of_ncpm {P : Finset (Fin n)} {M : Finset (Fin n × Fin n)} (h : NCPM P M) (q : Fin n) :
    ((P \ lefts M).filter (· ≤ q)).card ≤ ((lefts M).filter (· ≤ q)).card := by
  rw [sdiff_lefts h]
  have e1 : (rights M).filter (· ≤ q) = (M.filter (fun c => c.2 ≤ q)).image Prod.snd := by
    ext p; simp only [rights, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hq⟩; exact ⟨c, ⟨hc, hq⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hq⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, hq⟩
  have e2 : (lefts M).filter (· ≤ q) = (M.filter (fun c => c.1 ≤ q)).image Prod.fst := by
    ext p; simp only [lefts, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hq⟩; exact ⟨c, ⟨hc, hq⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hq⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, hq⟩
  rw [e1, e2, card_image_of_injOn (fun c hc c' hc' he => snd_inj h (mem_filter.mp hc).1
      (mem_filter.mp hc').1 he),
    card_image_of_injOn (fun c hc c' hc' he => fst_inj h (mem_filter.mp hc).1
      (mem_filter.mp hc').1 he)]
  apply card_le_card
  intro c hc
  obtain ⟨hcM, hq⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hcM, le_trans (le_of_lt (h.lt c hcM)) hq⟩


section Faces

variable {m : ℕ}

open Classical in
/-- The class of arc `j`: arcs not separated from `j` by any chord. -/
def cls (M : Finset (Fin (2 * m) × Fin (2 * m))) (j : Fin (2 * m)) : Finset (Fin (2 * m)) :=
  univ.filter (fun k => ∀ c ∈ M, (chordInside c j ↔ chordInside c k))

def IsFace (M : Finset (Fin (2 * m) × Fin (2 * m))) (F : Finset (Fin (2 * m))) : Prop :=
  F.Nonempty ∧ ∀ j ∈ F, ∀ k : Fin (2 * m), k ∈ F ↔ ∀ c ∈ M, (chordInside c j ↔ chordInside c k)

lemma mem_cls {M : Finset (Fin (2 * m) × Fin (2 * m))} {j k : Fin (2 * m)} :
    k ∈ cls M j ↔ ∀ c ∈ M, (chordInside c j ↔ chordInside c k) := by
  simp [cls]

lemma isFace_iff (M : Finset (Fin (2 * m) × Fin (2 * m))) (F : Finset (Fin (2 * m))) :
    IsFace M F ↔ ∃ j, F = cls M j := by
  constructor
  · rintro ⟨⟨j, hj⟩, hF⟩
    refine ⟨j, ?_⟩
    ext k
    rw [hF j hj k, mem_cls]
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, mem_cls.mpr (fun c _ => Iff.rfl)⟩, fun j' hj' k => ?_⟩
    rw [mem_cls]
    have h' := mem_cls.mp hj'
    constructor
    · intro hk c hc; exact (h' c hc).symm.trans (hk c hc)
    · intro hk c hc; exact (h' c hc).trans (hk c hc)

lemma inside_self (c : Fin (2 * m) × Fin (2 * m)) (hc : c.1 < c.2) : chordInside c c.1 :=
  ⟨le_rfl, hc⟩

lemma cls_card {M : Finset (Fin (2 * m) × Fin (2 * m))} (h : NCPM univ M) (hm : 1 ≤ m) :
    (univ.image (cls M)).card = M.card + 1 := by
  classical
  set last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩ with hlast
  have hnotlast : ∀ c ∈ M, ¬ chordInside c last := by
    rintro c hc ⟨-, h2⟩
    have := c.2.isLt
    rw [Fin.lt_def] at h2
    simp only [hlast] at h2
    omega
  -- every class is the class of `last` or of a left endpoint
  have hcover : univ.image (cls M) = insert (cls M last) (M.image (fun c => cls M c.1)) := by
    ext F
    simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : ∃ c ∈ M, chordInside c j
      · right
        have hne : (M.filter (fun c => chordInside c j)).Nonempty := by
          obtain ⟨c, hc, hcj⟩ := hj; exact ⟨c, mem_filter.mpr ⟨hc, hcj⟩⟩
        obtain ⟨c, hcf, hmin⟩ := (M.filter (fun c => chordInside c j)).exists_min_image
          (fun c => (c.2 : ℕ) - c.1) hne
        obtain ⟨hc, hcj⟩ := mem_filter.mp hcf
        refine ⟨c, hc, ?_⟩
        ext k
        rw [mem_cls, mem_cls]
        have key : ∀ c' ∈ M, (chordInside c' j ↔ chordInside c' c.1) := by
          intro c' hc'
          by_cases hcc : c' = c
          · subst hcc; exact ⟨fun _ => inside_self c' (h.lt c' hc'), fun _ => hcj⟩
          have hd := h.disj c' hc' c hc hcc
          have hlt := h.lt c hc
          have hlt' := h.lt c' hc'
          obtain ⟨hcj1, hcj2⟩ := hcj
          constructor
          · rintro ⟨h1, h2⟩
            have hc'1 : c'.1 < c.1 := by
              rcases lt_trichotomy c'.1 c.1 with h3 | h3 | h3
              · exact h3
              · exact absurd h3 hd.1
              · exfalso
                have h4 : c'.2 < c.2 := by
                  rcases lt_trichotomy c'.2 c.2 with h5 | h5 | h5
                  · exact h5
                  · exact absurd h5 hd.2.2.2
                  · exact absurd ⟨h3, lt_of_le_of_lt h1 hcj2, h5⟩ (h.nc c hc c' hc')
                have := hmin c' (mem_filter.mpr ⟨hc', ⟨h1, h2⟩⟩)
                rw [Fin.lt_def] at h3 h4
                omega
            exact ⟨le_of_lt hc'1, lt_of_le_of_lt hcj1 h2⟩
          · rintro ⟨h1, h2⟩
            have hc'1 : c'.1 < c.1 := lt_of_le_of_ne h1 hd.1
            have h4 : c.2 < c'.2 := by
              rcases lt_trichotomy c'.2 c.2 with h5 | h5 | h5
              · exact absurd ⟨hc'1, h2, h5⟩ (h.nc c' hc' c hc)
              · exact absurd h5 hd.2.2.2
              · exact h5
            exact ⟨le_trans (le_of_lt hc'1) hcj1, lt_trans hcj2 h4⟩
        constructor
        · intro hk c' hc'; exact (key c' hc').trans (hk c' hc')
        · intro hk c' hc'; exact (key c' hc').symm.trans (hk c' hc')
      · left
        push Not at hj
        ext k
        rw [mem_cls, mem_cls]
        constructor
        · intro hk c hc
          have e : (chordInside c j ↔ chordInside c last) :=
            ⟨fun h1 => absurd h1 (hj c hc), fun h1 => absurd h1 (hnotlast c hc)⟩
          exact e.symm.trans (hk c hc)
        · intro hk c hc
          have e : (chordInside c j ↔ chordInside c last) :=
            ⟨fun h1 => absurd h1 (hj c hc), fun h1 => absurd h1 (hnotlast c hc)⟩
          exact e.trans (hk c hc)
    · rintro (rfl | ⟨c, _, rfl⟩)
      · exact ⟨last, rfl⟩
      · exact ⟨c.1, rfl⟩
  rw [hcover, card_insert_of_notMem, card_image_of_injOn]
  · intro c hc c' hc' he
    simp only at he
    by_contra hne
    -- `c'.1` is separated from `c.1`
    have hmem : c'.1 ∈ cls M c'.1 := mem_cls.mpr (fun _ _ => Iff.rfl)
    rw [← he, mem_cls] at hmem
    have hd := h.disj c hc c' hc' hne
    by_cases hin : chordInside c c'.1
    · have h1 : c.1 < c'.1 := lt_of_le_of_ne hin.1 hd.1
      have := (hmem c' hc').mpr (inside_self c' (h.lt c' hc'))
      exact absurd this.1 (not_le.mpr h1)
    · exact hin ((hmem c hc).mp (inside_self c (h.lt c hc)))
  · intro hmem
    obtain ⟨c, hc, he⟩ := mem_image.mp hmem
    have hl : last ∈ cls M last := mem_cls.mpr (fun _ _ => Iff.rfl)
    rw [← he, mem_cls] at hl
    exact hnotlast c hc ((hl c hc).mp (inside_self c (h.lt c hc)))

end Faces


section Count

variable {m : ℕ}

lemma mem_annulus (d : DiagramData m) :
    d ∈ annulusDiagrams m 0 ↔ NCPM univ d.1 ∧ IsFace d.1 d.2 := by
  classical
  unfold annulusDiagrams
  rw [mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro hd
    have h0 : NCPM (lefts d.1 ∪ rights d.1) d.1 :=
      { lt := hd.chord_lt
        memP := fun c hc => ⟨mem_union_left _ (mem_image_of_mem _ hc),
          mem_union_right _ (mem_image_of_mem _ hc)⟩
        disj := hd.chord_disjoint
        nc := hd.noncrossing
        cover := by
          intro p hp
          rcases mem_union.mp hp with hp | hp
          · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp; exact ⟨c, hc, Or.inl rfl⟩
          · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp; exact ⟨c, hc, Or.inr rfl⟩ }
    have hcard := card_P h0
    have hc0 := hd.card_chords
    have huniv : lefts d.1 ∪ rights d.1 = univ := by
      apply eq_univ_of_card
      rw [hcard, Fintype.card_fin]
      omega
    rw [huniv] at h0
    exact ⟨h0, hd.face_nonempty, hd.face_class⟩
  · rintro ⟨h, hF1, hF2⟩
    have hcard := card_P h
    rw [card_univ, Fintype.card_fin] at hcard
    exact
      { chord_lt := h.lt
        chord_disjoint := h.disj
        noncrossing := h.nc
        card_chords := by omega
        face_nonempty := hF1
        face_class := hF2
        cut_on_face := by
          intro k hk
          obtain ⟨c, hc, hkc⟩ := h.cover k (mem_univ _)
          rcases hkc with hkc | hkc
          · exact absurd hkc (hk c hc).1
          · exact absurd hkc (hk c hc).2 }

open Classical in
def NCset (m : ℕ) : Finset (Finset (Fin (2 * m) × Fin (2 * m))) :=
  univ.filter (fun M => NCPM univ M)

open Classical in
def BallotSet (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  univ.filter (fun L => 2 * L.card = 2 * m ∧
    ∀ q, ((univ \ L).filter (· ≤ q)).card ≤ (L.filter (· ≤ q)).card)

lemma ncset_card (m : ℕ) : (NCset m).card = (BallotSet m).card := by
  classical
  apply card_bij (fun M _ => lefts M)
  · intro M hM
    have h := (mem_filter.mp hM).2
    simp only [BallotSet, mem_filter, mem_univ, true_and]
    refine ⟨?_, ballot_of_ncpm h⟩
    rw [card_lefts h]
    have := card_P h
    rw [card_univ, Fintype.card_fin] at this
    omega
  · intro M hM M' hM' he
    exact uniq (mem_filter.mp hM).2 (mem_filter.mp hM').2 he
  · intro L hL
    obtain ⟨h1, h2⟩ := (mem_filter.mp hL).2
    obtain ⟨M, hM, hlM⟩ := exists_ncpm (subset_univ L) (by rw [h1, card_univ, Fintype.card_fin]) h2
    exact ⟨M, mem_filter.mpr ⟨mem_univ _, hM⟩, hlM⟩

open Classical in
def word (L : Finset (Fin (2 * m))) : List DyckStep :=
  List.ofFn (fun i => if i ∈ L then DyckStep.U else DyckStep.D)

lemma word_length (L : Finset (Fin (2 * m))) : (word L).length = 2 * m := List.length_ofFn

lemma count_take (L : Finset (Fin (2 * m))) (i : ℕ) :
    ((word L).take i).count DyckStep.U = (L.filter (fun j : Fin (2 * m) => (j : ℕ) < i)).card ∧
    ((word L).take i).count DyckStep.D = ((univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i)).card := by
  classical
  induction i with
  | zero =>
    simp
  | succ i ih =>
    by_cases hi : i < 2 * m
    · have hi' : i < (word L).length := by rw [word_length]; exact hi
      rw [List.take_succ_eq_append_getElem hi', List.count_append, List.count_append,
        List.count_singleton, List.count_singleton, ih.1, ih.2]
      have hget : (word L)[i] = if (⟨i, hi⟩ : Fin (2 * m)) ∈ L then DyckStep.U else DyckStep.D := by
        simp [word]
      rw [hget]
      have e1 : L.filter (fun j : Fin (2 * m) => (j : ℕ) < i + 1) =
          L.filter (fun j : Fin (2 * m) => (j : ℕ) < i) ∪ L.filter (fun j : Fin (2 * m) => (j : ℕ) = i) := by
        ext j; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
      have e2 : (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i + 1) =
          (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i) ∪ (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) = i) := by
        ext j; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
      have d1 : Disjoint (L.filter (fun j : Fin (2 * m) => (j : ℕ) < i)) (L.filter (fun j : Fin (2 * m) => (j : ℕ) = i)) := by
        rw [disjoint_filter]; intro j _ h1 h2; exact absurd h2 (Nat.ne_of_lt h1)
      have d2 : Disjoint ((univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i))
          ((univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) = i)) := by
        rw [disjoint_filter]; intro j _ h1 h2; exact absurd h2 (Nat.ne_of_lt h1)
      rw [e1, e2, card_union_of_disjoint d1, card_union_of_disjoint d2]
      have s1 : L.filter (fun j : Fin (2 * m) => (j : ℕ) = i) =
          if (⟨i, hi⟩ : Fin (2 * m)) ∈ L then {⟨i, hi⟩} else ∅ := by
        ext j
        split_ifs with hm
        · simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨-, hj⟩; exact Fin.ext hj
          · rintro rfl; exact ⟨hm, rfl⟩
        · simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hj hji
          exact hm (by have : j = ⟨i, hi⟩ := Fin.ext hji; rw [← this]; exact hj)
      have s2 : (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) = i) =
          if (⟨i, hi⟩ : Fin (2 * m)) ∈ L then ∅ else {⟨i, hi⟩} := by
        ext j
        split_ifs with hm
        · simp only [mem_filter, mem_sdiff, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hj hji
          exact hj (by have : j = ⟨i, hi⟩ := Fin.ext hji; rw [this]; exact hm)
        · simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨-, hj⟩; exact Fin.ext hj
          · rintro rfl; exact ⟨hm, rfl⟩
      rw [s1, s2]
      by_cases hm : (⟨i, hi⟩ : Fin (2 * m)) ∈ L
      · simp [hm]
      · simp [hm]
    · have hle : (word L).length ≤ i := by rw [word_length]; omega
      rw [List.take_of_length_le (show (word L).length ≤ i + 1 by omega)]
      rw [List.take_of_length_le hle] at ih
      have e1 : L.filter (fun j : Fin (2 * m) => (j : ℕ) < i + 1) = L.filter (fun j : Fin (2 * m) => (j : ℕ) < i) := by
        apply filter_congr; intro j _; have := j.isLt; omega
      have e2 : (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i + 1) =
          (univ \ L).filter (fun j : Fin (2 * m) => (j : ℕ) < i) := by
        apply filter_congr; intro j _; have := j.isLt; omega
      rw [e1, e2]
      exact ih

lemma filter_lt_eq_le (S : Finset (Fin (2 * m))) (i : ℕ) (hi : 0 < i) (hm : 0 < m) :
    S.filter (fun j : Fin (2 * m) => (j : ℕ) < i) = S.filter (· ≤ (⟨min (i - 1) (2 * m - 1), by omega⟩ : Fin (2 * m))) := by
  apply filter_congr
  intro j _
  rw [Fin.le_def]
  simp only
  have := j.isLt
  omega

lemma ballot_card (m : ℕ) : (BallotSet m).card = catalan m := by
  classical
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan, ← card_univ]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    -- both sides have exactly one element
    have h1 : BallotSet 0 = {∅} := by
      ext L
      simp only [BallotSet, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro _; ext j; exact absurd j.isLt (by simp)
      · rintro rfl; simp
    rw [h1, card_singleton]
    symm
    rw [card_eq_one]
    refine ⟨⟨0, rfl⟩, ?_⟩
    ext ⟨p, hp⟩
    simp only [mem_univ, mem_singleton, true_iff]
    have hl := DyckWord.two_mul_semilength_eq_length (p := p)
    rw [hp] at hl
    have : p = 0 := by
      ext1
      exact List.eq_nil_of_length_eq_zero hl.symm
    subst this
    rfl
  -- the bijection `L ↦ word L`
  have hmk : ∀ L ∈ BallotSet m, ∃ q : {p : DyckWord // p.semilength = m}, q.1.toList = word L := by
    intro L hL
    obtain ⟨hcard, hbal⟩ := (mem_filter.mp hL).2
    have hcU : (word L).count DyckStep.U = L.card := by
      have := (count_take L (2 * m)).1
      rw [List.take_of_length_le (by rw [word_length])] at this
      rw [this]; congr 1
      apply filter_true_of_mem; intro j _; exact j.isLt
    have hcD : (word L).count DyckStep.D = (univ \ L).card := by
      have := (count_take L (2 * m)).2
      rw [List.take_of_length_le (by rw [word_length])] at this
      rw [this]; congr 1
      apply filter_true_of_mem; intro j _; exact j.isLt
    have hsd : (univ \ L).card = 2 * m - L.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    refine ⟨⟨⟨word L, by rw [hcU, hcD, hsd]; omega, fun i => ?_⟩, ?_⟩, rfl⟩
    · rw [(count_take L i).1, (count_take L i).2]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; simp
      · rw [filter_lt_eq_le _ i hi hmpos, filter_lt_eq_le _ i hi hmpos]
        exact hbal _
    · show (word L).count DyckStep.U = m
      rw [hcU]; omega
  refine card_bij (fun L hL => (hmk L hL).choose) (fun _ _ => mem_univ _) ?_ ?_
  · intro L hL L' hL' he
    have h1 := (hmk L hL).choose_spec
    have h2 := (hmk L' hL').choose_spec
    rw [he] at h1
    have hw : word L = word L' := h1.symm.trans h2
    ext j
    have := congrArg (fun l => l[(j : ℕ)]?) hw
    simp only [word, List.getElem?_ofFn] at this
    simp only [j.isLt, dite_true, Option.some.injEq] at this
    constructor
    · intro hj
      rw [if_pos hj] at this
      by_contra hj'
      rw [if_neg hj'] at this
      exact DyckStep.noConfusion this
    · intro hj
      rw [if_pos hj] at this
      by_contra hj'
      rw [if_neg hj'] at this
      exact DyckStep.noConfusion this
  · intro q _
    obtain ⟨p, hp⟩ := q
    have hlen : p.toList.length = 2 * m := by
      rw [← DyckWord.two_mul_semilength_eq_length (p := p), hp]
    set L : Finset (Fin (2 * m)) :=
      univ.filter (fun j => p.toList[(j : ℕ)]'(by rw [hlen]; exact j.isLt) = DyckStep.U) with hL
    have hw : word L = p.toList := by
      apply List.ext_getElem
      · rw [word_length, hlen]
      · intro i h1 h2
        simp only [word, List.getElem_ofFn, hL, mem_filter, mem_univ, true_and]
        split_ifs with hU
        · exact hU.symm
        · rcases DyckStep.dichotomy (p.toList[i]) with h | h
          · exact absurd h hU
          · exact h.symm
    have hLmem : L ∈ BallotSet m := by
      simp only [BallotSet, mem_filter, mem_univ, true_and]
      have hcU : p.toList.count DyckStep.U = L.card := by
        have := (count_take L (2 * m)).1
        rw [List.take_of_length_le (by rw [word_length]), hw] at this
        rw [this]; congr 1
        apply filter_true_of_mem; intro j _; exact j.isLt
      refine ⟨?_, fun q => ?_⟩
      · have := hp
        unfold DyckWord.semilength at this
        omega
      · have h := p.count_D_le_count_U ((q : ℕ) + 1)
        rw [← hw, (count_take L _).1, (count_take L _).2] at h
        have e : ∀ S : Finset (Fin (2 * m)), S.filter (fun j : Fin (2 * m) => (j : ℕ) < (q : ℕ) + 1) =
            S.filter (· ≤ q) := by
          intro S; apply filter_congr; intro j _; rw [Fin.le_def]; omega
        rw [e, e] at h
        exact h
    refine ⟨L, hLmem, ?_⟩
    apply Subtype.ext
    apply DyckWord.ext
    rw [(hmk L hLmem).choose_spec, hw]


lemma annulus_card (m : ℕ) (hm : 1 ≤ m) :
    (annulusDiagrams m 0).card = (m + 1) * catalan m := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := NCset m)]
  · have hfib : ∀ M ∈ NCset m, ((annulusDiagrams m 0).filter (fun d => d.1 = M)).card = m + 1 := by
      intro M hM
      have h := (mem_filter.mp hM).2
      have e : (annulusDiagrams m 0).filter (fun d => d.1 = M) =
          ((univ : Finset (Fin (2 * m))).image (cls M)).image (fun F => (M, F)) := by
        ext d
        rw [mem_filter, mem_annulus, mem_image]
        constructor
        · rintro ⟨⟨-, hF⟩, rfl⟩
          obtain ⟨j, hj⟩ := (isFace_iff _ _).mp hF
          exact ⟨d.2, mem_image.mpr ⟨j, mem_univ _, hj.symm⟩, rfl⟩
        · rintro ⟨F, hF, rfl⟩
          obtain ⟨j, -, hj⟩ := mem_image.mp hF
          exact ⟨⟨h, (isFace_iff _ _).mpr ⟨j, hj.symm⟩⟩, rfl⟩
      rw [e, card_image_of_injective _ (fun F F' he => by simpa using he), cls_card h hm]
      have := card_P h
      rw [card_univ, Fintype.card_fin] at this
      omega
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, ncset_card, ballot_card]
    ring
  · intro d hd
    exact mem_filter.mpr ⟨mem_univ _, ((mem_annulus d).mp hd).1⟩

end Count

end P1Aux

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (annulusDiagrams m 0).card = Nat.choose (2 * m) m := by
  rw [P1Aux.annulus_card m hm, succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
