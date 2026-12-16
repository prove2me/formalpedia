-- Prove2me | solution 1 for Zhang2026SptLpt.thm1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T11:46:25.895661+00:00
-- url     : https://prove2.me/submissions/146a661f-962a-4c8b-a585-6b026a04b462

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Theorems.hex_d1.hex_97.Thm_Zhang2026SptLpt_lemma1_increments
import Theorems.hex_65.hex_a5.Thm_Zhang2026SptLpt_lemma3
import Theorems.hex_e1.hex_3d.Thm_Zhang2026SptLpt_two_mul_G
import Theorems.hex_22.hex_00.Thm_Zhang2026SptLpt_thm5
import Mathlib

open Finset Zhang2026SptLpt

namespace ZSL26T1

/-! ### Relabelling the jobs in SPT order -/

/-- `π` lists the jobs in lexicographic `(p, index)` order. -/
def SortedBy {n : ℕ} (p : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a < b → p (π a) < p (π b) ∨ (p (π a) = p (π b) ∧ π a < π b)

lemma exists_sortedBy {n : ℕ} (p : Fin n → ℝ) : ∃ π, SortedBy p π := by
  let f : Fin n → Lex (ℝ × Fin n) := fun k => toLex (p k, k)
  have hf : Function.Injective f := fun a b hab => by
    have := congrArg (fun x => (ofLex x).2) hab
    simpa [f] using this
  refine ⟨Tuple.sort f, fun a b hab => ?_⟩
  have hle : f (Tuple.sort f a) ≤ f (Tuple.sort f b) := Tuple.monotone_sort f hab.le
  have hne : f (Tuple.sort f a) ≠ f (Tuple.sort f b) := fun he =>
    hab.ne ((Tuple.sort f).injective (hf he))
  have hlt := lt_of_le_of_ne hle hne
  simpa [f, Prod.Lex.toLex_lt_toLex] using hlt

lemma SortedBy.mono {n : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π) :
    Monotone (p ∘ π) := by
  intro a b hab
  rcases hab.lt_or_eq with h | h
  · rcases hπ a b h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  · simp [h]

lemma SortedBy.tie {n : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (a b : Fin n) (he : p (π a) = p (π b)) : a < b ↔ π a < π b := by
  constructor
  · intro h
    rcases hπ a b h with h1 | ⟨_, h1⟩
    · exact absurd he h1.ne
    · exact h1
  · intro h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (lt_irrefl _)
    · rcases hπ b a h1 with h2 | ⟨_, h2⟩
      · exact absurd he.symm h2.ne
      · exact absurd h (not_lt.mpr h2.le)

lemma prec_comp {n m : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (h : ℕ) (i : Fin m) (a b : Fin n) :
    prec (p ∘ π) h i a b ↔ prec p h i (π a) (π b) := by
  unfold prec
  simp only [Function.comp]
  split_ifs
  · constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, (hπ.tie a b h1).1 h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, (hπ.tie a b h1).2 h2⟩
  · constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, (hπ.tie a b h1).1 h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, (hπ.tie a b h1).2 h2⟩

lemma before_comp {n m : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (h : ℕ) (σ : Fin n → Fin m) (i : Fin m) (a : Fin n) :
    before (p ∘ π) h (σ ∘ π) i a = before p h σ i (π a) := by
  unfold before
  rw [sum_filter, sum_filter,
    ← Equiv.sum_comp π (fun k => if σ k = i ∧ k ≠ π a ∧ prec p h i k (π a) then p k else 0)]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.comp, prec_comp hπ, π.injective.ne_iff]

lemma compl_comp {n m : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) (a : Fin n) :
    compl (p ∘ π) s h (σ ∘ π) a = compl p s h σ (π a) := by
  unfold Zhang2026SptLpt.compl
  rw [before_comp hπ]
  rfl

lemma isNE_comp {n m : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) (hσ : IsNE p s h σ) :
    IsNE (p ∘ π) s h (σ ∘ π) := by
  intro a i
  rw [compl_comp hπ, before_comp hπ]
  exact hσ (π a) i

lemma totalCT_comp {n m : ℕ} {p : Fin n → ℝ} {π : Equiv.Perm (Fin n)} (hπ : SortedBy p π)
    (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) :
    totalCT (p ∘ π) s h (σ ∘ π) = totalCT p s h σ := by
  unfold totalCT
  simp_rw [compl_comp hπ]
  exact Equiv.sum_comp π (fun j => compl p s h σ j)

lemma schedCompl_comp {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ) (π : Equiv.Perm (Fin n))
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (a : Fin n) :
    schedCompl (p ∘ π) s (x.1 ∘ π, π.trans x.2) a = schedCompl p s x (π a) := by
  unfold schedCompl
  rw [sum_filter, sum_filter,
    ← Equiv.sum_comp π (fun k => if x.1 k = x.1 (π a) ∧ x.2 k ≤ x.2 (π a) then p k else 0)]
  rfl

lemma optTotal_comp_le {n m : ℕ} (hm : 0 < m) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (π : Equiv.Perm (Fin n)) :
    optTotal (p ∘ π) s ≤ optTotal p s := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold optTotal
  refine le_ciInf fun x => ?_
  have hbdd : BddBelow (Set.range fun y : (Fin n → Fin m) × Equiv.Perm (Fin n) =>
      ∑ j, schedCompl (p ∘ π) s y j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact sum_nonneg fun j _ => div_nonneg (sum_nonneg fun k _ => hp _) (hs _).le
  refine (ciInf_le hbdd (x.1 ∘ π, π.trans x.2)).trans (le_of_eq ?_)
  simp_rw [schedCompl_comp]
  exact Equiv.sum_comp π (fun j => schedCompl p s x j)

/-! ### Increments and the list-scheduling completion times -/

/-- The increment `Δ_j = p_j - p_{j-1}` (with `p_{-1} = 0`). -/
noncomputable def incr {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)

lemma incr_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) (j : Fin n) :
    0 ≤ incr p j := by
  unfold incr
  by_cases h0 : (j : ℕ) = 0
  · rw [dif_pos h0, sub_zero]; exact (hp j).le
  · rw [dif_neg h0, sub_nonneg]
    exact hpm (show (⟨(j : ℕ) - 1, by omega⟩ : Fin n) ≤ j from
      Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _))

lemma telescope {n : ℕ} (p : Fin n → ℝ) (k : Fin n) :
    ∑ l : Fin n, (if (l : ℕ) ≤ k then incr p l else 0) = p k := by
  set P : ℕ → ℝ := fun t => if h : t < n then p ⟨t, h⟩ else 0 with hP
  set D : ℕ → ℝ := fun t => P t - if t = 0 then 0 else P (t - 1) with hD
  have hDj : ∀ j : Fin n, incr p j = D j := by
    intro j
    simp only [incr, hD, hP, dif_pos j.isLt]
    by_cases h0 : (j : ℕ) = 0
    · simp only [h0, dif_pos, if_true, sub_zero, dif_pos (show (0:ℕ) < n by omega)]
      exact congrArg p (Fin.ext h0)
    · rw [dif_neg h0, if_neg h0, dif_pos (by omega)]
  have htel : ∀ K, ∑ t ∈ range (K + 1), D t = P K := by
    intro K
    induction K with
    | zero => simp [hD]
    | succ K ih =>
      rw [sum_range_succ, ih]
      simp only [hD, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      ring
  rw [sum_congr rfl fun j _ => by rw [hDj j]]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ (k : ℕ) then D t else 0) n, ← sum_filter]
  have hf : (range n).filter (fun t => t ≤ (k : ℕ)) = range ((k : ℕ) + 1) := by
    ext t; simp only [mem_filter, mem_range]; have := k.isLt; omega
  rw [hf, htel]
  simp [hP, k.isLt]

/-- `Ĉ(t) = Σ_{l ≤ t} Δ_l (⌊(t - l)/h⌋ + 1)`: the completion time of the job of rank `t` when
all jobs are list scheduled in SPT order on `h` identical machines. -/
noncomputable def chat {n : ℕ} (p : Fin n → ℝ) (h t : ℕ) : ℝ :=
  ∑ l : Fin n, if (l : ℕ) ≤ t then incr p l * (((t - l) / h + 1 : ℕ) : ℝ) else 0

lemma chat_mono {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) (h : ℕ)
    {t t' : ℕ} (htt : t ≤ t') : chat p h t ≤ chat p h t' := by
  unfold chat
  refine sum_le_sum fun l _ => ?_
  have hΔ := incr_nonneg p hp hpm l
  by_cases hl : (l : ℕ) ≤ t
  · rw [if_pos hl, if_pos (hl.trans htt)]
    refine mul_le_mul_of_nonneg_left ?_ hΔ
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right htt _)) 1
  · rw [if_neg hl]
    split_ifs
    · exact mul_nonneg hΔ (Nat.cast_nonneg _)
    · exact le_rfl

lemma p_le_chat {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) (h : ℕ)
    (j : Fin n) : p j ≤ chat p h j := by
  rw [← telescope p j]
  unfold chat
  refine sum_le_sum fun l _ => ?_
  split_ifs
  · have hΔ := incr_nonneg p hp hpm l
    have : (1 : ℝ) ≤ (((j - l) / h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  · exact le_rfl

lemma chat_step {n : ℕ} (p : Fin n → ℝ) (h : ℕ) (hh : 1 ≤ h) (j : Fin n) (hj : h ≤ (j : ℕ)) :
    p j + chat p h ((j : ℕ) - h) = chat p h j := by
  rw [← telescope p j]
  unfold chat
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases h1 : (l : ℕ) ≤ (j : ℕ) - h
  · rw [if_pos (by omega), if_pos h1, if_pos (by omega)]
    have e : ((j : ℕ) - l) / h = ((j : ℕ) - h - l) / h + 1 := by
      rw [show (j : ℕ) - l = ((j : ℕ) - h - l) + h by omega, Nat.add_div_right _ (by omega)]
    rw [e]
    push_cast
    ring
  · rw [if_neg h1]
    by_cases h2 : (l : ℕ) ≤ (j : ℕ)
    · rw [if_pos h2, if_pos h2]
      have e : ((j : ℕ) - l) / h = 0 := Nat.div_eq_of_lt (by omega)
      rw [e]
      simp
    · rw [if_neg h2, if_neg h2]
      simp

/-! ### The list-scheduling bound for an equilibrium on identical machines (sorted jobs) -/

lemma before_spt {n m : ℕ} (p : Fin n → ℝ) (hpm : Monotone p) (h : ℕ) (σ : Fin n → Fin m)
    (i : Fin m) (hi : (i : ℕ) < h) (j : Fin n) :
    before p h σ i j = ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k := by
  unfold before
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  unfold prec
  rw [if_pos hi]
  constructor
  · rintro ⟨h1, _, h3 | ⟨_, h3⟩⟩
    · exact ⟨h1, lt_of_not_ge fun hjk => absurd (hpm hjk) (not_le.mpr h3)⟩
    · exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.ne, ?_⟩
    rcases (hpm h2.le).lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, h2⟩

lemma compl_one {n m : ℕ} (p : Fin n → ℝ) (h : ℕ) (σ : Fin n → Fin m) (j : Fin n) :
    compl p (fun _ => (1 : ℝ)) h σ j = p j + before p h σ (σ j) j := by
  simp [Zhang2026SptLpt.compl]

lemma compl_le_chat {n m : ℕ} (h : ℕ) (hh : 1 ≤ h) (hhm : h ≤ m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hpm : Monotone p) (σ : Fin n → Fin m)
    (hσ : IsNE p (fun _ => (1 : ℝ)) h σ) (j : Fin n) :
    compl p (fun _ => (1 : ℝ)) h σ j ≤ chat p h j := by
  set H : Finset (Fin m) := univ.filter (fun i : Fin m => (i : ℕ) < h) with hHdef
  have hmemH : ∀ i : Fin m, i ∈ H ↔ (i : ℕ) < h := fun i => by simp [H]
  have hHcard : H.card = h := by
    rw [hHdef, Fin.card_filter_val_lt]; omega
  have hNE : ∀ (j : Fin n) (i : Fin m), compl p (fun _ => (1 : ℝ)) h σ j ≤ p j + before p h σ i j := by
    intro j i
    have := hσ j i
    simpa using this
  have key : ∀ N : ℕ, ∀ j : Fin n, (j : ℕ) = N → compl p (fun _ => (1 : ℝ)) h σ j ≤ chat p h j := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro j hjN
      by_cases hA : ∃ i ∈ H, ∀ k : Fin n, k < j → σ k ≠ i
      · obtain ⟨i, hiH, hi⟩ := hA
        have hb : before p h σ i j = 0 := by
          rw [before_spt p hpm h σ i ((hmemH i).1 hiH) j]
          refine sum_eq_zero fun k hk => ?_
          simp only [mem_filter, mem_univ, true_and] at hk
          exact absurd hk.1 (hi k hk.2)
        have := hNE j i
        rw [hb, add_zero] at this
        exact this.trans (p_le_chat p hp hpm h j)
      · push Not at hA
        -- the last job before `j` on each SPT machine
        set S : Fin m → Finset (Fin n) := fun i => univ.filter (fun k => σ k = i ∧ k < j)
          with hSdef
        have hSne : ∀ i ∈ H, (S i).Nonempty := by
          intro i hi
          obtain ⟨k, hk1, hk2⟩ := hA i hi
          exact ⟨k, by simp [S, hk1, hk2]⟩
        let K : Fin m → Fin n := fun i => if hne : (S i).Nonempty then (S i).max' hne else j
        have hKmem : ∀ i ∈ H, K i ∈ S i := by
          intro i hi
          simp only [K, dif_pos (hSne i hi)]
          exact max'_mem _ _
        have hKσ : ∀ i ∈ H, σ (K i) = i := fun i hi => by
          have := hKmem i hi; simp only [S, mem_filter, mem_univ, true_and] at this; exact this.1
        have hKlt : ∀ i ∈ H, K i < j := fun i hi => by
          have := hKmem i hi; simp only [S, mem_filter, mem_univ, true_and] at this; exact this.2
        have hKmax : ∀ i ∈ H, ∀ k ∈ S i, k ≤ K i := by
          intro i hi k hk
          simp only [K, dif_pos (hSne i hi)]
          exact le_max' _ _ hk
        -- the load before `j` on machine `i` equals the completion time of `K i`
        have hW : ∀ i ∈ H, before p h σ i j = compl p (fun _ => (1 : ℝ)) h σ (K i) := by
          intro i hi
          rw [compl_one, hKσ i hi, before_spt p hpm h σ i ((hmemH i).1 hi),
            before_spt p hpm h σ i ((hmemH i).1 hi)]
          change ∑ k ∈ S i, p k = _
          rw [← add_sum_erase _ _ (hKmem i hi)]
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [S, mem_erase, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hne, h1, h2⟩
            exact ⟨h1, lt_of_le_of_ne (hKmax i hi k (by simp [S, h1, h2])) hne⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.ne, h1, h2.trans (hKlt i hi)⟩
        have hHne : H.Nonempty := ⟨⟨0, by omega⟩, (hmemH _).2 (by simp; omega)⟩
        obtain ⟨i0, hi0, hmin⟩ := exists_min_image H K hHne
        -- `h` distinct jobs lie in `[K i0, j)`
        have hcard : h ≤ (j : ℕ) - (K i0 : ℕ) := by
          have hinj : Set.InjOn K H := by
            intro a ha b hb hab
            have := hKσ a ha; rw [hab, hKσ b hb] at this; exact this.symm
          have hmaps : Set.MapsTo K H (Finset.Ico (K i0) j) := by
            intro a ha
            simp only [coe_Ico, Set.mem_Ico]
            exact ⟨hmin a ha, hKlt a ha⟩
          have := card_le_card_of_injOn K hmaps hinj
          rw [hHcard, Fin.card_Ico] at this
          exact this
        have hK0 : (K i0 : ℕ) < N := by
          have := hKlt i0 hi0; rw [← hjN]; exact this
        have ih' := ih (K i0) hK0 (K i0) rfl
        calc compl p (fun _ => (1 : ℝ)) h σ j ≤ p j + before p h σ i0 j := hNE j i0
          _ = p j + compl p (fun _ => (1 : ℝ)) h σ (K i0) := by rw [hW i0 hi0]
          _ ≤ p j + chat p h (K i0) := by linarith
          _ ≤ p j + chat p h ((j : ℕ) - h) := by
              have := chat_mono p hp hpm h (show (K i0 : ℕ) ≤ (j : ℕ) - h by omega)
              linarith
          _ = chat p h j := chat_step p h hh j (by omega)
  exact key j j rfl

/-! ### Summing the list-scheduling completion times -/

lemma sum_div_succ (h : ℕ) (hh : 1 ≤ h) (q : ℕ) :
    ∑ u ∈ range q, (u / h + 1) = G h q := by
  induction q with
  | zero => simp [G]
  | succ q ih =>
    rw [sum_range_succ, ih]
    unfold G
    rw [sum_Icc_succ_top (by omega)]
    congr 1
    rw [show q + 1 + h - 1 = q + h by omega, Nat.add_div_right _ (by omega)]

lemma sum_chat {n : ℕ} (p : Fin n → ℝ) (h : ℕ) (hh : 1 ≤ h) :
    ∑ j : Fin n, chat p h j = ∑ l : Fin n, incr p l * (G h (n - l) : ℝ) := by
  unfold chat
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp_rw [← mul_ite_zero]
  rw [← mul_sum]
  congr 1
  have e1 : ∑ j : Fin n, (if (l : ℕ) ≤ (j : ℕ) then ((((j : ℕ) - l) / h + 1 : ℕ) : ℝ) else 0)
      = ∑ j ∈ range n, (if (l : ℕ) ≤ j then (((j - l) / h + 1 : ℕ) : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun j => if (l : ℕ) ≤ j then (((j - l) / h + 1 : ℕ) : ℝ) else 0) n
  rw [e1, ← sum_filter]
  have hf : (range n).filter (fun j => (l : ℕ) ≤ j) = Ico (l : ℕ) n := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [← sum_div_succ h hh (n - l)]
  push_cast
  rfl

/-! ### The centralized optimum on identical machines -/

lemma Dq_nonempty' {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (q : ℕ) :
    {x : ℝ | ∃ k : Fin m → ℕ, ∑ i, k i = q ∧ x = posCost s k}.Nonempty := by
  refine ⟨_, fun i => if i = ⟨0, hm⟩ then q else 0, ?_, rfl⟩
  simp

lemma G_le_Dq_one {m : ℕ} (hm : 0 < m) (q : ℕ) :
    (G m q : ℝ) ≤ Dq (fun _ : Fin m => (1 : ℝ)) q := by
  unfold Dq
  refine le_csInf (Dq_nonempty' _ hm q) ?_
  rintro x ⟨k, hk, rfl⟩
  unfold posCost
  have h2G' : (2 : ℝ) * (m * G m q) = q * q + m * q + ((q % m : ℕ) : ℝ) * (m - (q % m : ℕ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (two_mul_G m q hm)
    push_cast [Nat.cast_sub (Nat.mod_lt q hm).le] at h
    exact h
  have hqab : m * (q / m) + q % m = q := Nat.div_add_mod q m
  set a : ℕ := q / m
  set b : ℕ := q % m
  have hsum : ∑ i, (k i : ℝ) = q := by exact_mod_cast hk
  have hsq : ∀ i, ((k i : ℝ) - a) ≤ ((k i : ℝ) - a) ^ 2 := by
    intro i
    rcases le_or_gt (k i) a with h1 | h1
    · have : (k i : ℝ) ≤ a := by exact_mod_cast h1
      nlinarith
    · have : (a : ℝ) + 1 ≤ k i := by exact_mod_cast h1
      nlinarith
  have hS := sum_le_sum fun i (_ : i ∈ univ) => hsq i
  have e1 : ∑ i, ((k i : ℝ) - a) = q - m * a := by
    rw [sum_sub_distrib, hsum]; simp
  have e2 : ∑ i, ((k i : ℝ) - a) ^ 2 = ∑ i, (k i : ℝ) ^ 2 - 2 * a * q + m * a ^ 2 := by
    have : ∀ i, ((k i : ℝ) - a) ^ 2 = (k i : ℝ) ^ 2 - 2 * a * k i + a ^ 2 := fun i => by ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
    simp
  have e3 : ∑ i, (k i : ℝ) * (k i + 1) / (2 * 1) = (∑ i, (k i : ℝ) ^ 2 + q) / 2 := by
    rw [← hsum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [e3]
  have hq : (q : ℝ) = m * a + b := by exact_mod_cast hqab.symm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [e1, e2] at hS
  have hG : (G m q : ℝ) = (q * q + m * q + b * (m - b)) / (2 * m) := by
    field_simp
    linarith
  rw [hG, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hS' : (m : ℝ) * (q - m * a) ≤ m * (∑ i, (k i : ℝ) ^ 2 - 2 * a * q + m * a ^ 2) :=
    mul_le_mul_of_nonneg_left hS hmpos.le
  rw [hq] at hS' ⊢
  nlinarith

/-! ### The upper bound -/

lemma upper_sorted {n m : ℕ} (h : ℕ) (hh : 1 ≤ h) (hhm : h < m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hpm : Monotone p) (σ : Fin n → Fin m)
    (hσ : IsNE p (fun _ => (1 : ℝ)) h σ) :
    totalCT p (fun _ : Fin m => (1 : ℝ)) h σ ≤
      ((m : ℝ) / h) * optTotal p (fun _ : Fin m => (1 : ℝ)) := by
  have hm : 0 < m := by omega
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [lemma1_increments m (fun _ => (1 : ℝ)) hm (fun _ => one_pos) n p hp hpm]
  unfold totalCT
  calc ∑ j, compl p (fun _ => (1 : ℝ)) h σ j ≤ ∑ j : Fin n, chat p h j :=
        sum_le_sum fun j _ => compl_le_chat h hh hhm.le p hp hpm σ hσ j
    _ = ∑ l : Fin n, incr p l * (G h (n - l) : ℝ) := sum_chat p h hh
    _ ≤ ∑ l : Fin n, incr p l * (((m : ℝ) / h) * Dq (fun _ : Fin m => (1 : ℝ)) (n - l)) := by
        refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (incr_nonneg p hp hpm l)
        have h3 : ((h * G h (n - l) : ℕ) : ℝ) ≤ ((m * G m (n - l) : ℕ) : ℝ) := by
          exact_mod_cast lemma3 (n - l) h m hh hhm.le
        push_cast at h3
        have h4 := G_le_Dq_one hm (n - l)
        have h5 : (m : ℝ) * G m (n - l) ≤ m * Dq (fun _ : Fin m => (1 : ℝ)) (n - l) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hhpos]
        linarith
    _ = ((m : ℝ) / h) * ∑ l : Fin n,
          (p l - (if h0 : (l : ℕ) = 0 then 0 else p ⟨(l : ℕ) - 1, by omega⟩)) *
            Dq (fun _ : Fin m => (1 : ℝ)) (n - l) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        unfold incr
        ring

theorem upperF_identical (m h : ℕ) (hh : 1 ≤ h) (hhm : h < m) :
    UpperF (fun _ : Fin m => (1 : ℝ)) h ((m : ℝ) / h) := by
  intro n p hp σ hσ
  obtain ⟨π, hπ⟩ := exists_sortedBy p
  have h1 := upper_sorted h hh hhm (p ∘ π) (fun j => hp (π j)) hπ.mono (σ ∘ π)
    (isNE_comp hπ _ h σ hσ)
  rw [totalCT_comp hπ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact optTotal_comp_le (by omega) p (fun j => (hp j).le) _ (fun _ => one_pos) π

end ZSL26T1

open Finset Filter Topology Zhang2026SptLpt in
theorem solution (m h : ℕ) (hh : 1 ≤ h) (hhm : h < m) :
    PoAFEq (fun _ : Fin m => (1 : ℝ)) h ((m : ℝ) / h) := by
  refine ⟨ZSL26T1.upperF_identical m h hh hhm, ?_⟩
  have h5 := thm5 m h (fun _ : Fin m => (1 : ℝ)) hh hhm (fun _ => one_pos) monotone_const
  have e : (∑ i : Fin m, (1 : ℝ)) / ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), (1 : ℝ)
      = (m : ℝ) / h := by
    rw [sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hhm.le]
    simp
  rw [e] at h5
  exact h5
