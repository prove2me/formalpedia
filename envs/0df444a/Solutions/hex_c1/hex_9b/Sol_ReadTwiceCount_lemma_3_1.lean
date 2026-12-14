-- Prove2me | solution 1 for ReadTwiceCount.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:56.815963+00:00
-- url     : https://prove2.me/submissions/7aec3eae-131f-40a6-927d-9e2b96d04d2b

import Mathlib
import Definitions.hex_37.hex_09.Def_ReadTwiceCount_pFalse

open ReadTwiceCount
open scoped Classical

variable {M : ℕ}

private def holds (σ : Fin M → Bool) (C : List (Lit M)) : Prop :=
  ∃ l ∈ C, σ l.1 = l.2

private lemma eval_iff (H : Formula M) (σ : Fin M → Bool) :
    H.eval σ = true ↔ ∀ C ∈ H.clauses, holds σ C := by
  simp [Formula.eval, holds]

private def usesVar (v : Fin M) (C : List (Lit M)) : Prop :=
  ∃ l ∈ C, l.1 = v

-- The number of distinct affected clauses is bounded by the occurrence count.
private lemma affected_le (H : Formula M) (v : Fin M) :
    (H.clauses.toFinset.filter (usesVar v)).card ≤ H.occ v := by
  unfold Formula.occ
  induction H.clauses with
  | nil => simp
  | cons C L ih =>
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.sum_cons]
    split
    · rename_i h
      have hp : 0 < C.countP (fun l => l.1 = v) := by
        simpa only [List.countP_pos_iff, decide_eq_true_eq, usesVar] using h
      apply (Finset.card_insert_le _ _).trans
      omega
    · exact ih.trans (Nat.le_add_left _ _)

private def toggle (v : Fin M) (σ : Fin M → Bool) (w : Fin M) : Bool :=
  if w = v then !(σ w) else σ w

private lemma toggle_inj (v : Fin M) : Function.Injective (toggle v) := by
  apply Function.Involutive.injective
  intro σ
  funext w
  by_cases hw : w = v <;> simp [toggle, hw]

private lemma toggle_agree {σ τ : Fin M → Bool} {v w : Fin M}
    (hv : σ v ≠ τ v) (hw : σ w = τ w) : toggle v σ w = τ w := by
  have hne : w ≠ v := by rintro rfl; contradiction
  simp [toggle, hne, hw]

private lemma lost_clause {σ : Fin M → Bool} {v : Fin M} {C : List (Lit M)}
    (h : holds σ C) (h' : ¬ holds (toggle v σ) C) : usesVar v C := by
  obtain ⟨l, hl, he⟩ := h
  refine ⟨l, hl, ?_⟩
  by_contra hn
  exact h' ⟨l, hl, by simp [toggle, hn, he]⟩

private def trueSet (H : Formula M) (h : Lit M) :=
  Finset.univ.filter fun σ : Fin M → Bool => H.eval σ = true ∧ σ h.1 = h.2

private lemma count_split (H : Formula M) (h : Lit M) :
    (trueSet H h).card + falseCount H h = Z H := by
  simpa only [Finset.filter_filter, trueSet, falseCount, Z] using
    (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun σ : Fin M → Bool => H.eval σ = true)
      (fun σ => σ h.1 = h.2))

private lemma count_lower (H : Formula M) (h : Lit M) (hD : IsDangling H h) :
    falseCount H h ≤ (trueSet H h).card := by
  have hu := affected_le H h.1
  unfold falseCount trueSet
  apply Finset.card_le_card_of_injOn (toggle h.1) _ (toggle_inj h.1).injOn
  intro σ hσ
  obtain ⟨hs, hf⟩ := (Finset.mem_filter.mp hσ).2
  have ht : toggle h.1 σ h.1 = h.2 := by simp [toggle, Bool.eq_not_of_ne hf]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ht⟩
  apply (eval_iff H _).mpr
  intro C hC
  by_contra hbad
  have hc : C ∈ H.clauses.toFinset.filter (usesVar h.1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hC,
      lost_clause ((eval_iff H σ).mp hs C hC) hbad⟩
  have hp := Finset.card_pos.mpr ⟨C, hc⟩
  obtain ⟨D, hD', hd⟩ := hD.2 (le_antisymm hD.1 (hp.trans_le hu))
  have he : C = D := Finset.card_le_one.mp (hu.trans hD.1) C hc D
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hD', h, hd, rfl⟩)
  exact hbad ⟨h, he.symm ▸ hd, ht⟩

-- T consists of clauses not yet secured by agreement with the fixed model τ.
-- All failures in S are confined to at most one clause of T, incident to v.
private lemma repair_bound (H : Formula M) (h : Lit M) (hRT : ReadTwice H)
    (τ : Fin M → Bool) (hτ : H.eval τ = true) (hf : τ h.1 ≠ h.2)
    (T : Finset (List (Lit M))) (S : Finset (Fin M → Bool)) (v : Fin M)
    (hT : T ⊆ H.clauses.toFinset)
    (hv : (T.filter (usesVar v)).card ≤ 1)
    (hq : ∀ σ ∈ S, σ h.1 = τ h.1)
    (hlock : ∀ σ ∈ S, ∀ C ∈ H.clauses, C ∉ T →
      ∃ l ∈ C, σ l.1 = l.2 ∧ τ l.1 = l.2)
    (hfail : ∀ σ ∈ S, ∀ C ∈ H.clauses, ¬ holds σ C → usesVar v C) :
    S.card ≤ (T.card + 1) * falseCount H h := by
  induction T using Finset.strongInductionOn generalizing S v with
  | _ T ih =>
    let B := S.filter fun σ => ¬ H.eval σ = true
    have good : (S.filter fun σ => H.eval σ = true).card ≤ falseCount H h := by
      unfold falseCount
      apply Finset.card_le_card
      intro σ hσ
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, (hq σ hs) ▸ hf⟩
    have total : (S.filter fun σ => H.eval σ = true).card + B.card = S.card :=
      Finset.card_filter_add_card_filter_not _
    rw [add_mul, one_mul]
    suffices B.card ≤ T.card * falseCount H h by omega
    by_cases hb : B.Nonempty
    · have failure : ∀ σ ∈ B, ∃ C ∈ H.clauses, ¬ holds σ C := by
        intro σ hσ
        have he := (Finset.mem_filter.mp hσ).2
        rw [eval_iff] at he
        push Not at he
        exact he
      have affected : ∀ σ ∈ B, ∀ C ∈ H.clauses, ¬ holds σ C → C ∈ T.filter (usesVar v) := by
        intro σ hσ C hc hn
        have hs := (Finset.mem_filter.mp hσ).1
        refine Finset.mem_filter.mpr ⟨?_, hfail σ hs C hc hn⟩
        by_contra hct
        obtain ⟨l, hl, he, _⟩ := hlock σ hs C hc hct
        exact hn ⟨l, hl, he⟩
      obtain ⟨ρ, hρ⟩ := hb
      obtain ⟨C, hC, hn⟩ := failure ρ hρ
      have hc := affected ρ hρ C hC hn
      have hct := (Finset.mem_filter.mp hc).1
      have unique : ∀ σ ∈ B, ∀ D ∈ H.clauses, ¬ holds σ D → D = C :=
        fun σ hσ D hd hn => Finset.card_le_one.mp hv D (affected σ hσ D hd hn) C hc
      -- Flip the same variable for the entire failing set B, securing C permanently.
      obtain ⟨l, hl, he⟩ := (eval_iff H τ).mp hτ C hC
      have disagree : ∀ σ ∈ B, σ l.1 ≠ τ l.1 := by
        intro σ hσ eq
        obtain ⟨D, hd, hn⟩ := failure σ hσ
        have eqD := unique σ hσ D hd hn
        exact hn ⟨l, eqD.symm ▸ hl, eq.trans he⟩
      have fixed : ∀ σ ∈ B, toggle l.1 σ l.1 = l.2 := by
        intro σ hσ
        simp [toggle, Bool.eq_not_of_ne (disagree σ hσ), he]
      rw [← Finset.card_image_of_injective B (toggle_inj l.1),
        ← Finset.card_erase_add_one hct]
      apply ih (T.erase C) (Finset.erase_ssubset hct) _ l.1
      · exact (Finset.erase_subset _ _).trans hT
      · have hle := (Finset.card_le_card (Finset.filter_subset_filter (usesVar l.1) hT)).trans
          ((affected_le H l.1).trans (hRT l.1))
        rw [Finset.filter_erase, Finset.card_erase_of_mem
          (Finset.mem_filter.mpr ⟨hct, show usesVar l.1 C from ⟨l, hl, rfl⟩⟩)]
        omega
      · intro σ hσ
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
        exact toggle_agree (disagree ρ hρ) (hq ρ (Finset.mem_filter.mp hρ).1)
      · intro σ hσ D hd hdt
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
        by_cases eq : D = C
        · subst D
          exact ⟨l, hl, fixed ρ hρ, he⟩
        have hn : D ∉ T := fun ht => hdt (Finset.mem_erase.mpr ⟨eq, ht⟩)
        obtain ⟨k, hk, h1, h2⟩ := hlock ρ (Finset.mem_filter.mp hρ).1 D hd hn
        exact ⟨k, hk, (toggle_agree (disagree ρ hρ) (h1.trans h2.symm)).trans h2, h2⟩
      · intro σ hσ D hd hn
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
        apply lost_clause _ hn
        by_contra hbad
        have eq := unique ρ hρ D hd hbad
        exact hn ⟨l, eq.symm ▸ hl, fixed ρ hρ⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]

private lemma count_upper (H : Formula M) (h : Lit M) (hRT : ReadTwice H)
    (hD : IsDangling H h) (hP : IsPositive H h) :
    (trueSet H h).card ≤ (H.clauses.length + 1) * falseCount H h := by
  have hpos : 0 < falseCount H h := by
    by_contra! hn
    have hp := hP.2
    simp [pFalse, Nat.eq_zero_of_le_zero hn] at hp
  obtain ⟨τ, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨hτ, hf⟩ := (Finset.mem_filter.mp ht).2
  rw [← Finset.card_image_of_injective (trueSet H h) (toggle_inj h.1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.add_le_add_right H.clauses.toFinset_card_le 1))
  apply repair_bound H h hRT τ hτ hf H.clauses.toFinset _ h.1 (Finset.Subset.refl _)
    ((affected_le H h.1).trans hD.1)
  · intro σ hσ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    have he := (Finset.mem_filter.mp hρ).2.2
    simp [toggle, he, Bool.eq_not_of_ne hf]
  · intro σ hσ C hc hn
    exact (hn (List.mem_toFinset.mpr hc)).elim
  · intro σ hσ C hc hn
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    exact lost_clause ((eval_iff H ρ).mp (Finset.mem_filter.mp hρ).2.1 C hc) hn

theorem solution {M : ℕ} (H : Formula M) (h : Lit M) (hRT : ReadTwice H) (hN : Normalized H)
    (hD : IsDangling H h) (hP : IsPositive H h) :
    1 ≤ yCoord H h ∧ yCoord H h ≤ (H.clauses.length : ℚ) + 1 ∧
      1 / ((H.clauses.length : ℚ) + 2) ≤ pFalse H h := by
  -- Counting distinct affected clauses works even without normalization.
  clear hN
  have lo : 2 * falseCount H h ≤ Z H := by
    rw [two_mul, ← count_split]
    exact Nat.add_le_add_right (count_lower H h hD) _
  have hi : Z H ≤ (H.clauses.length + 2) * falseCount H h := by
    rw [← count_split, show H.clauses.length + 2 = H.clauses.length + 1 + 1 by rfl,
      add_mul, one_mul]
    exact Nat.add_le_add_right (count_upper H h hRT hD hP) _
  have zpos : 0 < (Z H : ℚ) := by exact_mod_cast hP.1
  have pl : 1 / ((H.clauses.length : ℚ) + 2) ≤ pFalse H h := by
    apply (div_le_div_iff₀ (by positivity) zpos).mpr
    rw [one_mul, mul_comm (falseCount H h : ℚ)]
    exact_mod_cast hi
  have pu : pFalse H h ≤ 1 / 2 := by
    apply (div_le_div_iff₀ zpos (by norm_num : (0 : ℚ) < 2)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast lo
  have a := one_div_le_one_div_of_le hP.2 pu
  have b := one_div_le_one_div_of_le (by positivity) pl
  rw [one_div_one_div] at a b
  unfold yCoord
  exact ⟨by linarith, by linarith, pl⟩
