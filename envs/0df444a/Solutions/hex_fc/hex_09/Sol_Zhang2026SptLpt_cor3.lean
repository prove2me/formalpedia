-- Prove2me | solution 1 for Zhang2026SptLpt.cor3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:03:25.002268+00:00
-- url     : https://prove2.me/submissions/05e05e7f-d46d-4934-a5bf-45551d555ce0

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

open Finset Filter Topology Zhang2026SptLpt

namespace M7T5

variable {m : ℕ}

noncomputable def gstep (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty)
    (c : Fin m → ℕ) : Fin m :=
  Classical.choose (A.exists_min_image (fun i => ((c i : ℝ) + 1) / s i) hA)

lemma gstep_spec (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (c : Fin m → ℕ) :
    gstep s A hA c ∈ A ∧ ∀ i ∈ A, ((c (gstep s A hA c) : ℝ) + 1) / s (gstep s A hA c)
      ≤ ((c i : ℝ) + 1) / s i :=
  Classical.choose_spec (A.exists_min_image (fun i => ((c i : ℝ) + 1) / s i) hA)

noncomputable def gcnt (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    ℕ → Fin m → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun i => gcnt s A hA t i + if i = gstep s A hA (gcnt s A hA t) then 1 else 0

noncomputable def gch (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) : Fin m :=
  gstep s A hA (gcnt s A hA t)

lemma gcnt_succ (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) (i : Fin m) :
    gcnt s A hA (t + 1) i = gcnt s A hA t i + if i = gch s A hA t then 1 else 0 := rfl

lemma gcnt_eq (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) (i : Fin m) :
    gcnt s A hA t i = ((range t).filter (fun u => gch s A hA u = i)).card := by
  induction t with
  | zero => simp [gcnt]
  | succ t ih =>
    rw [gcnt_succ, ih, range_add_one, filter_insert]
    by_cases hi : gch s A hA t = i
    · subst hi
      rw [if_pos rfl, if_pos rfl, card_insert_of_notMem]
      simp
    · rw [if_neg (Ne.symm hi), if_neg hi]; simp

lemma gch_mem (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) :
    gch s A hA t ∈ A := (gstep_spec s A hA _).1

lemma gch_min (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) :
    ∀ i ∈ A, ((gcnt s A hA t (gch s A hA t) : ℝ) + 1) / s (gch s A hA t)
      ≤ ((gcnt s A hA t i : ℝ) + 1) / s i := (gstep_spec s A hA _).2

lemma gcnt_sum (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) :
    ∑ i ∈ A, gcnt s A hA t i = t := by
  simp_rw [gcnt_eq]
  rw [← card_eq_sum_card_fiberwise (fun u _ => gch_mem s A hA u)]
  simp

lemma gcnt_le (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t : ℕ) (i : Fin m) :
    gcnt s A hA t i ≤ t := by
  rw [gcnt_eq]; exact (card_filter_le _ _).trans (by simp)

lemma gcnt_balance (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (A : Finset (Fin m)) (hA : A.Nonempty)
    (t : ℕ) : ∀ i ∈ A, ∀ k ∈ A,
      (gcnt s A hA t i : ℝ) / s i ≤ ((gcnt s A hA t k : ℝ) + 1) / s k := by
  induction t with
  | zero =>
    intro i _ k _
    simp only [gcnt, Nat.cast_zero, zero_div, zero_add]
    exact le_of_lt (by have := hs k; positivity)
  | succ t ih =>
    intro i hi k hk
    have hmono : ((gcnt s A hA t k : ℝ) + 1) / s k ≤ ((gcnt s A hA (t+1) k : ℝ) + 1) / s k := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (hs k))
      rw [gcnt_succ]; push_cast; split_ifs <;> simp
    rw [gcnt_succ]
    by_cases hig : i = gch s A hA t
    · rw [if_pos hig]; subst hig
      push_cast
      exact (gch_min s A hA t k hk).trans hmono
    · rw [if_neg hig]; simp only [add_zero]
      exact (ih i hi k hk).trans hmono

lemma gcnt_lower (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (A : Finset (Fin m)) (hA : A.Nonempty)
    (t : ℕ) : (t : ℝ) ≤ ((gcnt s A hA t (gch s A hA t) : ℝ) + 1) / s (gch s A hA t)
      * ∑ i ∈ A, s i := by
  have h1 : (t : ℝ) = ∑ i ∈ A, (gcnt s A hA t i : ℝ) := by
    rw [← Nat.cast_sum, gcnt_sum]
  rw [h1, mul_sum]
  apply sum_le_sum
  intro i hi
  have := gcnt_balance s hs A hA t i hi _ (gch_mem s A hA t)
  rw [div_le_iff₀ (hs i)] at this
  exact this

lemma gcnt_upper (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (A : Finset (Fin m)) (hA : A.Nonempty)
    (t : ℕ) : ((gcnt s A hA t (gch s A hA t) : ℝ) + 1) / s (gch s A hA t)
      * ∑ i ∈ A, s i ≤ t + A.card := by
  have h1 : (t : ℝ) + A.card = ∑ i ∈ A, ((gcnt s A hA t i : ℝ) + 1) := by
    rw [sum_add_distrib, ← Nat.cast_sum, gcnt_sum]; simp
  rw [h1, mul_sum]
  apply sum_le_sum
  intro i hi
  have := gch_min s A hA t i hi
  rw [le_div_iff₀ (hs i)] at this
  exact this

lemma sum_fin_ite (n t : ℕ) (ht : t ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k : Fin n, (if (k : ℕ) < t ∧ P k then (1 : ℝ) else 0)
      = (((range t).filter P).card : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < t ∧ P k then (1 : ℝ) else 0) n]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext k; simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

end M7T5

lemma M7T5.sum_range_id_real (N : ℕ) : ∑ i ∈ range N, (i : ℝ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

open M7T5 in
theorem lowerF_aux (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) :
    LowerF s h ((∑ i, s i) / ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) := by
  intro ε hε
  set A : Finset (Fin m) := univ.filter (fun i : Fin m => (i : ℕ) < h) with hAdef
  have hmemA : ∀ i : Fin m, i ∈ A ↔ (i : ℕ) < h := fun i => by simp [A]
  have hA : A.Nonempty := ⟨⟨0, by omega⟩, (hmemA _).2 (by simp; omega)⟩
  have hU : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  set S : ℝ := ∑ i, s i with hSdef
  set a : ℝ := ∑ i ∈ A, s i with hadef
  set s0 : ℝ := s ⟨0, by omega⟩ with hs0def
  have hs0 : 0 < s0 := hs _
  have ha : 0 < a := sum_pos (fun i _ => hs i) hA
  have hS : 0 < S := sum_pos (fun i _ => hs i) hU
  have hsS : ∀ i, s i ≤ S := fun i => single_le_sum (fun j _ => le_of_lt (hs j)) (mem_univ i)
  have hs0le : ∀ i, s0 ≤ s i := fun i => hmono (Fin.mk_le_mk.mpr (Nat.zero_le _) |>.trans_eq rfl)
  set L : ℕ := m - h with hLdef
  set K : ℝ := m / a + (S / a) * L * (1 + 3 * L * S / s0) / s0 with hKdef
  have hK : 0 ≤ K := by positivity
  set N : ℕ := ⌈2 * S * K / ε⌉₊ + 2 with hNdef
  have hN2 : (2:ℝ) ≤ N := by simp [N]
  have hNK : 2 * S * K / ε < (N:ℝ) - 1 := by
    have := Nat.le_ceil (2 * S * K / ε)
    simp only [N]; push_cast; linarith
  set B : ℝ := ((N:ℝ) + 2) / s0 with hBdef
  have hB : 0 < B := by positivity
  have hBs : ∀ i, (N:ℝ) + 2 ≤ B * s i := by
    intro i; rw [hBdef, div_mul_eq_mul_div, le_div_iff₀ hs0]
    have := hs0le i; nlinarith
  let σ : Fin (N + L) → Fin m := fun j =>
    if hj : (j : ℕ) < N then gch s A hA j else ⟨h + ((j : ℕ) - N), by have := j.isLt; omega⟩
  let p : Fin (N + L) → ℝ := fun j => if (j : ℕ) < N then 1 else B * s (σ j)
  have hσs : ∀ j : Fin (N + L), (j : ℕ) < N → σ j = gch s A hA j := fun j hj => dif_pos hj
  have hσb : ∀ j : Fin (N + L), ¬ (j : ℕ) < N → (σ j : ℕ) = h + ((j : ℕ) - N) := by
    intro j hj; simp [σ, hj]
  have hps : ∀ j : Fin (N + L), (j : ℕ) < N → p j = 1 := fun j hj => if_pos hj
  have hpb : ∀ j : Fin (N + L), ¬ (j : ℕ) < N → p j = B * s (σ j) := fun j hj => if_neg hj
  have hσA : ∀ j : Fin (N + L), (j : ℕ) < N → (σ j : ℕ) < h := by
    intro j hj; rw [hσs j hj]; exact (hmemA _).1 (gch_mem s A hA _)
  have hpos : ∀ j, 0 < p j := by
    intro j; by_cases hj : (j : ℕ) < N
    · rw [hps j hj]; norm_num
    · rw [hpb j hj]; exact mul_pos hB (hs _)
  have hbef0 : ∀ i j, 0 ≤ before p h σ i j := fun i j => sum_nonneg (fun k _ => (hpos k).le)
  have hbefge : ∀ i j k, σ k = i → k ≠ j → prec p h i k j → p k ≤ before p h σ i j := by
    intro i j k h1 h2 h3
    exact single_le_sum (f := p) (fun k _ => (hpos k).le) (by simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, h2, h3⟩)
  -- big jobs
  have hbj : ∀ i : Fin m, h ≤ (i : ℕ) → ∃ k : Fin (N + L), ¬ (k : ℕ) < N ∧ σ k = i ∧ p k = B * s i := by
    intro i hi
    refine ⟨⟨N + ((i : ℕ) - h), by have := i.isLt; omega⟩, by simp, ?_, ?_⟩
    · apply Fin.ext; rw [hσb _ (by simp)]; simp; omega
    · have hk : σ ⟨N + ((i : ℕ) - h), by have := i.isLt; omega⟩ = i := by
        apply Fin.ext; rw [hσb _ (by simp)]; simp; omega
      rw [hpb _ (by simp), hk]
  -- small befores
  have hbefS : ∀ j : Fin (N + L), (j : ℕ) < N → ∀ i : Fin m, (i : ℕ) < h →
      before p h σ i j = gcnt s A hA j i := by
    intro j hj i hi
    unfold before
    rw [sum_filter, gcnt_eq, ← sum_fin_ite (N + L) j (by omega) (fun u => gch s A hA u = i)]
    apply sum_congr rfl; intro k _
    have hprec : (k : ℕ) < N → (prec p h i k j ↔ (k : ℕ) < j) := by
      intro hk; unfold prec; rw [if_pos hi, hps k hk, hps j hj]
      simp only [lt_irrefl, false_or, true_and, Fin.lt_iff_val_lt_val]
    split_ifs with h1 h2 h2
    · rw [hps k (by omega)]
    · exfalso
      by_cases hk : (k : ℕ) < N
      · exact h2 ⟨(hprec hk).1 h1.2.2, by rw [← hσs k hk]; exact h1.1⟩
      · have := hσb k hk; rw [h1.1] at this; omega
    · exfalso
      have hk : (k : ℕ) < N := by omega
      exact h1 ⟨by rw [hσs k hk]; exact h2.2, fun e => by rw [e] at h2; omega, (hprec hk).2 h2.1⟩
    · rfl
  have hcS : ∀ j : Fin (N + L), (hj : (j : ℕ) < N) → Zhang2026SptLpt.compl p s h σ j
      = ((gcnt s A hA j (gch s A hA j) : ℝ) + 1) / s (gch s A hA j) := by
    intro j hj
    unfold Zhang2026SptLpt.compl
    rw [hbefS j hj _ (hσA j hj), hσs j hj, hps j hj, add_comm (1:ℝ)]
  have hbefB : ∀ j : Fin (N + L), ¬ (j : ℕ) < N → before p h σ (σ j) j = 0 := by
    intro j hj
    unfold before; apply sum_eq_zero; intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    obtain ⟨hk1, hk2, _⟩ := hk
    exfalso
    by_cases hkN : (k : ℕ) < N
    · have e1 := hσA k hkN; have e2 := hσb j hj; rw [hk1] at e1; omega
    · apply hk2; apply Fin.ext; have e1 := hσb k hkN; have e2 := hσb j hj; rw [hk1] at e1; omega
  have hcB : ∀ j : Fin (N + L), ¬ (j : ℕ) < N → Zhang2026SptLpt.compl p s h σ j = B := by
    intro j hj
    unfold Zhang2026SptLpt.compl
    rw [hbefB j hj, hpb j hj, add_zero, mul_div_assoc, div_self (hs _).ne', mul_one]
  refine ⟨N + L, p, hpos, σ, ?_, ?_⟩
  · -- Nash equilibrium
    intro j i
    by_cases hj : (j : ℕ) < N
    · rw [hcS j hj]
      by_cases hi : (i : ℕ) < h
      · rw [hbefS j hj i hi, hps j hj, add_comm (1:ℝ)]
        exact gch_min s A hA j i ((hmemA i).2 hi)
      · obtain ⟨k, hkN, hk1, hk2⟩ := hbj i (by omega)
        have hle : B * s i ≤ before p h σ i j := by
          rw [← hk2]
          apply hbefge i j k hk1 (fun e => by rw [e] at hkN; exact hkN hj)
          unfold prec; rw [if_neg hi]; left; rw [hps j hj, hk2]; linarith [hBs i]
        have h1 := gch_min s A hA j ⟨0, by omega⟩ ((hmemA _).2 (by simp; omega))
        have h2 : (gcnt s A hA j ⟨0, by omega⟩ : ℝ) ≤ N := by
          have := gcnt_le s A hA j ⟨0, by omega⟩
          exact_mod_cast (this.trans hj.le)
        have h3 : B ≤ (p j + before p h σ i j) / s i := by
          rw [le_div_iff₀ (hs i), hps j hj]; linarith
        have h4 : ((gcnt s A hA j ⟨0, by omega⟩ : ℝ) + 1) / s0 ≤ B := by
          rw [hBdef]; exact div_le_div_of_nonneg_right (by linarith) hs0.le
        exact h1.trans (h4.trans h3)
    · rw [hcB j hj]
      by_cases hij : i = σ j
      · subst hij
        have := hcB j hj; unfold Zhang2026SptLpt.compl at this; rw [this]
      · rw [le_div_iff₀ (hs i)]
        have hpj := hpb j hj
        by_cases hss : s i ≤ s (σ j)
        · have := mul_le_mul_of_nonneg_left hss hB.le
          linarith [hbef0 i j]
        · push_neg at hss
          have hi : h ≤ (i : ℕ) := by
            by_contra hi
            have : i ≤ σ j := by
              rw [Fin.le_def]; have := hσb j hj; omega
            exact absurd (hmono this) (not_le.mpr hss)
          obtain ⟨k, hkN, hk1, hk2⟩ := hbj i hi
          have hle : B * s i ≤ before p h σ i j := by
            rw [← hk2]
            apply hbefge i j k hk1 (fun e => by rw [e] at hk1; exact hij hk1.symm)
            unfold prec; rw [if_neg (by omega)]; left; rw [hpj, hk2]
            exact mul_lt_mul_of_pos_left hss hB
          have := mul_pos hB (hs (σ j))
          linarith
  · -- the ratio
    set Q : ℝ := (N : ℝ) * (N - 1) / 2 with hQdef
    have hQpos : 0 < Q := by rw [hQdef]; have : (1:ℝ) ≤ N - 1 := by linarith
                             positivity
    -- lower bound for the equilibrium
    have hNE : Q / a ≤ totalCT p s h σ := by
      unfold totalCT
      rw [Fin.sum_univ_add]
      have hb : 0 ≤ ∑ r : Fin L, Zhang2026SptLpt.compl p s h σ (Fin.natAdd N r) :=
        sum_nonneg (fun r _ => div_nonneg (add_nonneg (hpos _).le (hbef0 _ _)) (hs _).le)
      have hsm : ∑ r : Fin N, (r : ℝ) / a ≤ ∑ r : Fin N, Zhang2026SptLpt.compl p s h σ (Fin.castAdd L r) := by
        apply sum_le_sum; intro r _
        have hj : ((Fin.castAdd L r : Fin (N + L)) : ℕ) < N := by simp
        rw [hcS _ hj, div_le_iff₀ ha]
        have := gcnt_lower s hs A hA r
        simpa using this
      have hsum : ∑ r : Fin N, (r : ℝ) / a = Q / a := by
        rw [← sum_div, Fin.sum_univ_eq_sum_range (fun r => (r : ℝ)) N, sum_range_id_real]
      linarith
    -- upper bound for the optimum
    let σ' : Fin (N + L) → Fin m := fun j =>
      if (j : ℕ) < N then gch s univ hU j else ⟨0, by omega⟩
    let x : (Fin (N + L) → Fin m) × Equiv.Perm (Fin (N + L)) := (σ', Equiv.refl _)
    haveI : Nonempty ((Fin (N + L) → Fin m) × Equiv.Perm (Fin (N + L))) := ⟨x⟩
    have hopt0 : 0 ≤ optTotal p s := by
      apply le_ciInf; intro y
      exact sum_nonneg (fun j _ => div_nonneg (sum_nonneg (fun k _ => (hpos k).le)) (hs _).le)
    have hopt1 : optTotal p s ≤ ∑ j, schedCompl p s x j :=
      ciInf_le (Finite.bddBelow_range _) x
    have hPtot : ∑ k, p k ≤ N + L * (B * S) := by
      rw [Fin.sum_univ_add]
      have e1 : ∑ r : Fin N, p (Fin.castAdd L r) = N := by
        rw [sum_congr rfl (fun r _ => hps (Fin.castAdd L r) (by simp))]; simp
      have e2 : ∑ r : Fin L, p (Fin.natAdd N r) ≤ ∑ r : Fin L, B * S := by
        apply sum_le_sum; intro r _
        rw [hpb _ (by simp)]
        exact mul_le_mul_of_nonneg_left (hsS _) hB.le
      rw [e1]; simp at e2; linarith
    have hsmall : ∀ r : Fin N, schedCompl p s x (Fin.castAdd L r) ≤ ((r : ℝ) + m) / S := by
      intro r
      have hj : ((Fin.castAdd L r : Fin (N + L)) : ℕ) = r := by simp
      have hσ'j : σ' (Fin.castAdd L r) = gch s univ hU r := by
        simp only [σ']; rw [if_pos (by rw [hj]; exact r.isLt), hj]
      have hnum : ∑ k ∈ univ.filter (fun k => x.1 k = x.1 (Fin.castAdd L r)
          ∧ x.2 k ≤ x.2 (Fin.castAdd L r)), p k = (gcnt s univ hU (r + 1) (gch s univ hU r) : ℝ) := by
        rw [sum_filter, gcnt_eq, ← sum_fin_ite (N + L) (r + 1) (by omega)
          (fun u => gch s univ hU u = gch s univ hU r)]
        apply sum_congr rfl; intro k _
        have hle : k ≤ Fin.castAdd L r ↔ (k : ℕ) < r + 1 := by
          rw [Fin.le_def, hj]; omega
        split_ifs with h1 h2 h2 <;> simp only [x, Equiv.refl_apply, hσ'j] at h1
        · rw [hps k (by have := hle.1 h1.2; omega)]
        · exfalso; apply h2
          have hk : (k : ℕ) < N := by have := hle.1 h1.2; omega
          refine ⟨hle.1 h1.2, ?_⟩
          have := h1.1; simp only [σ'] at this; rw [if_pos hk] at this; exact this
        · exfalso; apply h1
          have hk : (k : ℕ) < N := by omega
          refine ⟨?_, hle.2 h2.1⟩
          simp only [σ']; rw [if_pos hk]; exact h2.2
        · rfl
      unfold schedCompl
      rw [hnum]
      simp only [x]; rw [hσ'j, gcnt_succ, if_pos rfl]
      push_cast
      rw [le_div_iff₀ hS]
      have := gcnt_upper s hs univ hU r
      simpa using this
    have hbig : ∀ r : Fin L, schedCompl p s x (Fin.natAdd N r) ≤ (N + L * (B * S)) / s0 := by
      intro r
      have hσ'j : σ' (Fin.natAdd N r) = ⟨0, by omega⟩ := by
        simp only [σ']; rw [if_neg (by simp)]
      unfold schedCompl
      simp only [x]; rw [hσ'j]
      apply div_le_div_of_nonneg_right _ hs0.le
      refine le_trans ?_ hPtot
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => (hpos k).le)
    set U : ℝ := (Q + N * m) / S + L * ((N + L * (B * S)) / s0) with hUdef
    have hoptU : optTotal p s ≤ U := by
      refine hopt1.trans ?_
      rw [Fin.sum_univ_add]
      have e1 : ∑ r : Fin N, schedCompl p s x (Fin.castAdd L r) ≤ ∑ r : Fin N, ((r : ℝ) + m) / S :=
        sum_le_sum (fun r _ => hsmall r)
      have e2 : ∑ r : Fin L, schedCompl p s x (Fin.natAdd N r) ≤ ∑ r : Fin L, (N + L * (B * S)) / s0 :=
        sum_le_sum (fun r _ => hbig r)
      have e3 : ∑ r : Fin N, ((r : ℝ) + m) / S = (Q + N * m) / S := by
        rw [← sum_div, sum_add_distrib, Fin.sum_univ_eq_sum_range (fun r => (r : ℝ)) N,
          sum_range_id_real]
        rw [hQdef]; simp
      rw [e3] at e1; simp at e2
      rw [hUdef]; linarith
    -- arithmetic
    have hB3 : B ≤ 3 * N / s0 := div_le_div_of_nonneg_right (by linarith) hs0.le
    have hcU : (S / a) * U ≤ Q / a + K * N := by
      have e1 : (S / a) * U = Q / a + N * m / a + (S / a) * (L * ((N + L * (B * S)) / s0)) := by
        rw [hUdef]; field_simp
      have e2 : (S / a) * (L * ((N + L * (B * S)) / s0))
          ≤ (S / a) * (L * ((N + L * ((3 * N / s0) * S)) / s0)) := by gcongr
      have e3 : (S / a) * (L * ((N + L * ((3 * N / s0) * S)) / s0)) + N * m / a = K * N := by
        rw [hKdef]; field_simp; ring
      linarith
    have hεU : ε * (Q / S) ≤ ε * U := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      rw [hUdef]
      have : Q / S ≤ (Q + N * m) / S :=
        div_le_div_of_nonneg_right (by have : (0:ℝ) ≤ N * m := by positivity
                                       linarith) hS.le
      have : 0 ≤ (L : ℝ) * ((N + L * (B * S)) / s0) := by positivity
      linarith
    have hKN : K * N < ε * (Q / S) := by
      have h1 : 2 * S * K < (N - 1) * ε := (div_lt_iff₀ hε).1 hNK
      have hN0 : (0:ℝ) < N := by linarith
      have h2 : K * N * (2 * S) < ε * (N * (N - 1)) := by
        have := mul_lt_mul_of_pos_left h1 hN0
        linarith
      have h3 : ε * (Q / S) = ε * (N * (N - 1)) / (2 * S) := by rw [hQdef]; ring
      rw [h3, lt_div_iff₀ (by positivity)]
      exact h2
    by_cases hc : 0 ≤ S / a - ε
    · calc (S / a - ε) * optTotal p s ≤ (S / a - ε) * U := mul_le_mul_of_nonneg_left hoptU hc
        _ = (S / a) * U - ε * U := by ring
        _ < Q / a := by linarith
        _ ≤ totalCT p s h σ := hNE
    · push_neg at hc
      calc (S / a - ε) * optTotal p s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hopt0
        _ < Q / a := div_pos hQpos ha
        _ ≤ totalCT p s h σ := hNE


namespace M7U

lemma level {n m : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (σ : Fin n → Fin m)
    (c : ℝ) (hc : ∀ i, c * s i ≤ ∑ i, s i) (e : Fin n → ℝ) (he : ∀ k, 0 ≤ e k) :
    c * ∑ k, e k + ∑ k, ∑ j, e k * e j ≤ (∑ i, s i) * (∑ k, e k / s (σ k)
      + ∑ k, ∑ j, (if σ k = σ j then e k * e j / s (σ k) else 0)) := by
  set S := ∑ i, s i with hSdef
  have hS : 0 < S := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have h1 : c * ∑ k, e k ≤ S * ∑ k, e k / s (σ k) := by
    rw [mul_sum, mul_sum]; apply sum_le_sum; intro k _
    rw [mul_div_assoc', le_div_iff₀ (hs _)]
    have := hc (σ k); have := he k; nlinarith
  have h2 : ∑ k, ∑ j, e k * e j ≤ S * ∑ k, ∑ j, (if σ k = σ j then e k * e j / s (σ k) else 0) := by
    set nn : Fin m → ℝ := fun i => ∑ k, if σ k = i then e k else 0 with hnn
    have hsum : ∑ i, nn i = ∑ k, e k := by
      simp only [nn]; rw [sum_comm]; simp
    have hsq : ∑ i, nn i ^ 2 / s i
        = ∑ k, ∑ j, (if σ k = σ j then e k * e j / s (σ k) else 0) := by
      simp only [nn]
      calc ∑ i, (∑ k, if σ k = i then e k else 0) ^ 2 / s i
          = ∑ i, ∑ k, ∑ j, (if σ k = i ∧ σ j = i then e k * e j / s i else 0) := by
            apply sum_congr rfl; intro i _
            rw [sq, sum_mul_sum, sum_div]; apply sum_congr rfl; intro k _
            rw [sum_div]; apply sum_congr rfl; intro j _
            by_cases hk : σ k = i <;> by_cases hj : σ j = i <;> simp [hk, hj]
        _ = ∑ k, ∑ j, ∑ i, (if σ k = i ∧ σ j = i then e k * e j / s i else 0) := by
            rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]
        _ = _ := by
            apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _
            rw [Finset.sum_eq_single (σ k)]
            · by_cases hkj : σ k = σ j
              · simp [hkj]
              · simp [hkj, Ne.symm hkj]
            · intro i _ hi; rw [if_neg]; rintro ⟨h, _⟩; exact hi h.symm
            · simp
    have hsed := sq_sum_div_le_sum_sq_div univ nn (fun i _ => hs i)
    rw [hsum, hsq, div_le_iff₀ hS] at hsed
    have : ∑ k, ∑ j, e k * e j = (∑ k, e k) ^ 2 := by rw [sq, sum_mul_sum]
    rw [this]; linarith
  rw [mul_add]; linarith

lemma zero_case {n m : ℕ} (s : Fin m → ℝ) (σ : Fin n → Fin m) (c : ℝ) (p : Fin n → ℝ)
    (hz : ∀ k, p k = 0) :
    c * ∑ k, p k + ∑ k, ∑ j, min (p k) (p j) ≤ (∑ i, s i) * (∑ k, p k / s (σ k)
      + ∑ k, ∑ j, (if σ k = σ j then min (p k) (p j) / s (σ k) else 0)) := by
  simp [hz]

lemma key {n m : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (σ : Fin n → Fin m)
    (c : ℝ) (hc : ∀ i, c * s i ≤ ∑ i, s i) : ∀ (N : ℕ) (p : Fin n → ℝ), (∀ k, 0 ≤ p k) →
    (univ.filter (fun k => 0 < p k)).card ≤ N →
    c * ∑ k, p k + ∑ k, ∑ j, min (p k) (p j) ≤ (∑ i, s i) * (∑ k, p k / s (σ k)
      + ∑ k, ∑ j, (if σ k = σ j then min (p k) (p j) / s (σ k) else 0)) := by
  intro N
  induction N with
  | zero =>
    intro p hp hcard
    apply zero_case
    intro k
    by_contra hne
    have hk : k ∈ univ.filter (fun k => 0 < p k) := by
      simp only [mem_filter, mem_univ, true_and]; exact lt_of_le_of_ne (hp k) (Ne.symm hne)
    rw [card_eq_zero.mp (Nat.le_zero.mp hcard)] at hk; simp at hk
  | succ N ih =>
    intro p hp hcard
    by_cases hP : (univ.filter (fun k => 0 < p k)).Nonempty
    · obtain ⟨k0, hk0, hmin⟩ := (univ.filter (fun k => 0 < p k)).exists_min_image p hP
      set μ := p k0 with hμdef
      have hμ : 0 < μ := (mem_filter.1 hk0).2
      set S := ∑ i, s i with hSdef
      obtain ⟨e, hedef⟩ : ∃ e : Fin n → ℝ, e = fun k => if 0 < p k then 1 else 0 := ⟨_, rfl⟩
      obtain ⟨p', hp'def⟩ : ∃ p' : Fin n → ℝ, p' = fun k => if 0 < p k then p k - μ else 0 :=
        ⟨_, rfl⟩
      have hpos : ∀ k, 0 < p k → p' k = p k - μ ∧ e k = 1 := by
        intro k hk; rw [hp'def, hedef]; simp [hk]
      have hnpos : ∀ k, ¬ 0 < p k → p k = 0 ∧ p' k = 0 ∧ e k = 0 := by
        intro k hk
        refine ⟨le_antisymm (not_lt.1 hk) (hp k), ?_, ?_⟩ <;> simp [hp'def, hedef, hk]
      have hpk : ∀ k, p k = p' k + μ * e k := by
        intro k; by_cases hk : 0 < p k
        · rw [(hpos k hk).1, (hpos k hk).2]; ring
        · rw [(hnpos k hk).1, (hnpos k hk).2.1, (hnpos k hk).2.2]; ring
      have hp'0 : ∀ k, 0 ≤ p' k := by
        intro k; by_cases hk : 0 < p k
        · rw [(hpos k hk).1]; linarith [hmin k (mem_filter.2 ⟨mem_univ _, hk⟩)]
        · rw [(hnpos k hk).2.1]
      have he0 : ∀ k, 0 ≤ e k := by
        intro k; by_cases hk : 0 < p k
        · rw [(hpos k hk).2]; norm_num
        · rw [(hnpos k hk).2.2]
      have hmink : ∀ k j, min (p k) (p j) = min (p' k) (p' j) + μ * (e k * e j) := by
        intro k j
        by_cases h1 : 0 < p k <;> by_cases h2 : 0 < p j
        · rw [(hpos k h1).1, (hpos k h1).2, (hpos j h2).1, (hpos j h2).2, min_sub_sub_right]
          ring
        · rw [(hnpos j h2).1, (hnpos j h2).2.1, (hnpos j h2).2.2, min_eq_right (hp k),
            min_eq_right (hp'0 k)]; ring
        · rw [(hnpos k h1).1, (hnpos k h1).2.1, (hnpos k h1).2.2, min_eq_left (hp j),
            min_eq_left (hp'0 j)]; ring
        · rw [(hnpos k h1).1, (hnpos k h1).2.1, (hnpos k h1).2.2, (hnpos j h2).1,
            (hnpos j h2).2.1]; simp
      have hcard' : (univ.filter (fun k => 0 < p' k)).card ≤ N := by
        have hsub : univ.filter (fun k => 0 < p' k) ⊆ (univ.filter (fun k => 0 < p k)).erase k0 := by
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk
          simp only [mem_erase, mem_filter, mem_univ, true_and]
          by_cases hkp : 0 < p k
          · refine ⟨?_, hkp⟩
            intro hkk; rw [hkk] at hk hkp; rw [(hpos k0 hkp).1] at hk; simp at hk; rw [← hμdef] at hk; exact lt_irrefl _ hk
          · rw [(hnpos k hkp).2.1] at hk; exact absurd hk (lt_irrefl 0)
        calc (univ.filter (fun k => 0 < p' k)).card
            ≤ ((univ.filter (fun k => 0 < p k)).erase k0).card := card_le_card hsub
          _ = (univ.filter (fun k => 0 < p k)).card - 1 := card_erase_of_mem hk0
          _ ≤ N := by omega
      have IH := ih p' hp'0 hcard'
      have hlev := level hm s hs σ c hc e he0
      have eL : c * ∑ k, p k + ∑ k, ∑ j, min (p k) (p j)
          = (c * ∑ k, p' k + ∑ k, ∑ j, min (p' k) (p' j))
            + μ * (c * ∑ k, e k + ∑ k, ∑ j, e k * e j) := by
        have h1 : ∑ k, p k = ∑ k, p' k + μ * ∑ k, e k := by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun k _ => hpk k)
        have h2 : ∑ k, ∑ j, min (p k) (p j)
            = ∑ k, ∑ j, min (p' k) (p' j) + μ * ∑ k, ∑ j, e k * e j := by
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun j _ => hmink k j)
        rw [h1, h2]; ring
      have eR : S * (∑ k, p k / s (σ k)
          + ∑ k, ∑ j, (if σ k = σ j then min (p k) (p j) / s (σ k) else 0))
          = S * (∑ k, p' k / s (σ k)
          + ∑ k, ∑ j, (if σ k = σ j then min (p' k) (p' j) / s (σ k) else 0))
          + μ * (S * (∑ k, e k / s (σ k)
          + ∑ k, ∑ j, (if σ k = σ j then e k * e j / s (σ k) else 0))) := by
        have h1 : ∑ k, p k / s (σ k) = ∑ k, p' k / s (σ k) + μ * ∑ k, e k / s (σ k) := by
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _
          rw [hpk k]; ring
        have h2 : ∑ k, ∑ j, (if σ k = σ j then min (p k) (p j) / s (σ k) else 0)
            = ∑ k, ∑ j, (if σ k = σ j then min (p' k) (p' j) / s (σ k) else 0)
              + μ * ∑ k, ∑ j, (if σ k = σ j then e k * e j / s (σ k) else 0) := by
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _
          split_ifs
          · rw [hmink k j]; ring
          · ring
        rw [h1, h2]; ring
      rw [eL, eR]
      have := mul_le_mul_of_nonneg_left hlev hμ.le
      linarith
    · apply zero_case
      intro k
      by_contra hne
      exact hP ⟨k, by simp only [mem_filter, mem_univ, true_and]
                      exact lt_of_le_of_ne (hp k) (Ne.symm hne)⟩

end M7U

open M7U in
theorem upperF (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hcs : ∀ i, (2 * (h : ℝ) - 1) * s i ≤ ∑ i, s i) :
    UpperF s h ((∑ i, s i) / ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) := by
  intro n p hp σ hNE
  set A : Finset (Fin m) := univ.filter (fun i : Fin m => (i : ℕ) < h) with hAdef
  have hmemA : ∀ i : Fin m, i ∈ A ↔ (i : ℕ) < h := fun i => by simp [A]
  have hA : A.Nonempty := ⟨⟨0, by omega⟩, (hmemA _).2 (by simp; omega)⟩
  have hm : 0 < m := by omega
  set S : ℝ := ∑ i, s i with hSdef
  set a : ℝ := ∑ i ∈ A, s i with hadef
  have ha : 0 < a := sum_pos (fun i _ => hs i) hA
  have hS : 0 < S := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hcardA : (A.card : ℝ) ≤ h := by
    have : A.card ≤ (range h).card := by
      rw [← card_map Fin.valEmbedding]
      apply card_le_card
      intro x hx
      simp only [Finset.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simpa using (hmemA i).1 hi
    simp at this; exact_mod_cast this
  -- Tf j k : contribution of job k ahead of j in SPT order
  set Tf : Fin n → Fin n → ℝ := fun j k =>
    if k ≠ j ∧ (p k < p j ∨ (p k = p j ∧ k < j)) then p k else 0 with hTf
  have hjob : ∀ j, a * Zhang2026SptLpt.compl p s h σ j ≤ h * p j + ∑ k, Tf j k := by
    intro j
    have h1 : ∀ i ∈ A, s i * Zhang2026SptLpt.compl p s h σ j ≤ p j + before p h σ i j := by
      intro i _
      have := hNE j i
      rw [le_div_iff₀ (hs i)] at this; linarith
    have h2 : a * Zhang2026SptLpt.compl p s h σ j ≤ ∑ i ∈ A, (p j + before p h σ i j) := by
      rw [hadef, sum_mul]; exact sum_le_sum h1
    have h3 : ∑ i ∈ A, before p h σ i j ≤ ∑ k, Tf j k := by
      unfold before
      calc ∑ i ∈ A, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ j ∧ prec p h i k j), p k
          = ∑ i ∈ A, ∑ k, (if σ k = i ∧ (k ≠ j ∧ (p k < p j ∨ (p k = p j ∧ k < j)))
              then p k else 0) := by
            apply sum_congr rfl; intro i hi
            rw [sum_filter]; apply sum_congr rfl; intro k _
            have : prec p h i k j ↔ (p k < p j ∨ (p k = p j ∧ k < j)) := by
              unfold prec; rw [if_pos ((hmemA i).1 hi)]
            simp only [this]
        _ = ∑ k, ∑ i ∈ A, (if σ k = i ∧ (k ≠ j ∧ (p k < p j ∨ (p k = p j ∧ k < j)))
              then p k else 0) := sum_comm
        _ ≤ ∑ k, Tf j k := by
            apply sum_le_sum; intro k _
            simp only [hTf]
            by_cases hT : k ≠ j ∧ (p k < p j ∨ (p k = p j ∧ k < j))
            · rw [if_pos hT]
              have : ∀ i ∈ A, (if σ k = i ∧ (k ≠ j ∧ (p k < p j ∨ (p k = p j ∧ k < j)))
                  then p k else 0) = if σ k = i then p k else 0 := by
                intro i _; by_cases hi : σ k = i <;> simp [hi, hT]
              rw [sum_congr rfl this, sum_ite_eq]; split_ifs <;> linarith [hp k]
            · simp [hT]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
    have : (A.card : ℝ) * p j ≤ h * p j := mul_le_mul_of_nonneg_right hcardA (hp j).le
    linarith
  have hF : a * totalCT p s h σ ≤ h * ∑ j, p j + ∑ j, ∑ k, Tf j k := by
    unfold totalCT; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum (fun j _ => hjob j)
  -- identity
  have hpt : ∀ k j, min (p k) (p j) = Tf j k + Tf k j + (if k = j then p k else 0) := by
    intro k j
    simp only [hTf]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hjk : j ≠ k := Ne.symm hkj
      rcases lt_trichotomy (p k) (p j) with hl | he | hg
      · simp [hkj, hjk, hl, not_lt.2 hl.le, ne_of_gt hl, min_eq_left hl.le]
      · rcases lt_or_gt_of_ne hkj with hl2 | hg2
        · simp [hkj, hjk, he, hl2, not_lt.2 hl2.le]
        · simp [hkj, hjk, he, hg2, not_lt.2 hg2.le]
      · simp [hkj, hjk, hg, not_lt.2 hg.le, ne_of_gt hg, min_eq_right hg.le]
  have hid : ∑ k, ∑ j, min (p k) (p j) = 2 * ∑ j, ∑ k, Tf j k + ∑ k, p k := by
    simp_rw [hpt]
    rw [sum_congr rfl (fun k _ => sum_add_distrib), sum_add_distrib]
    rw [sum_congr rfl (fun k _ => sum_add_distrib), sum_add_distrib]
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [sum_comm (f := fun k j => Tf j k)]
    ring
  -- schedule bound
  have hsched : ∀ x : (Fin n → Fin m) × Equiv.Perm (Fin n),
      a * totalCT p s h σ / S ≤ ∑ j, schedCompl p s x j := by
    intro x
    have hk := key hm s hs x.1 (2 * (h : ℝ) - 1) hcs n p (fun k => (hp k).le)
      ((card_filter_le _ _).trans (by simp))
    set W : Fin n → Fin n → ℝ := fun k j =>
      if x.1 k = x.1 j ∧ x.2 k ≤ x.2 j then p k / s (x.1 j) else 0 with hW
    have hsc : ∀ j, schedCompl p s x j = ∑ k, W k j := by
      intro j; unfold schedCompl; rw [sum_filter, sum_div]; apply sum_congr rfl; intro k _
      simp only [hW]; split_ifs <;> simp
    have hpw : ∀ k j, (if k = j then p k / s (x.1 k) else 0)
        + (if x.1 k = x.1 j then min (p k) (p j) / s (x.1 k) else 0) ≤ W k j + W j k := by
      intro k j
      simp only [hW]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hpi : x.2 k ≠ x.2 j := fun e => hkj (x.2.injective e)
        by_cases hσ : x.1 k = x.1 j
        · rcases lt_or_gt_of_ne hpi with hl | hg
          · simp only [hkj, if_false, hσ, true_and, le_of_lt hl, if_true, not_le.2 hl, zero_add, add_zero]
            exact div_le_div_of_nonneg_right (min_le_left _ _) (hs _).le
          · simp only [hkj, if_false, hσ, true_and, le_of_lt hg, if_true, not_le.2 hg, zero_add, add_zero]
            rw [← hσ]
            exact div_le_div_of_nonneg_right (min_le_right _ _) (hs _).le
        · have hσ' : x.1 j ≠ x.1 k := Ne.symm hσ
          simp [hkj, hσ, hσ']
    have hsum : ∑ k, p k / s (x.1 k)
        + ∑ k, ∑ j, (if x.1 k = x.1 j then min (p k) (p j) / s (x.1 k) else 0)
        ≤ 2 * ∑ j, schedCompl p s x j := by
      have e1 : ∑ k, p k / s (x.1 k) = ∑ k, ∑ j, (if k = j then p k / s (x.1 k) else 0) := by
        apply sum_congr rfl; intro k _; rw [sum_ite_eq]; simp
      have e2 : 2 * ∑ j, schedCompl p s x j = ∑ k, ∑ j, (W k j + W j k) := by
        simp_rw [hsc, sum_add_distrib]
        rw [sum_comm (f := fun k j => W k j)]
        ring
      rw [e1, e2, ← sum_add_distrib]
      apply sum_le_sum; intro k _
      rw [← sum_add_distrib]
      exact sum_le_sum (fun j _ => hpw k j)
    rw [div_le_iff₀ hS]
    have : 2 * (a * totalCT p s h σ) ≤ S * (2 * ∑ j, schedCompl p s x j) := by
      have := mul_le_mul_of_nonneg_left hsum hS.le
      linarith [hF, hid, hk]
    linarith
  haveI : Nonempty ((Fin n → Fin m) × Equiv.Perm (Fin n)) := ⟨(fun _ => ⟨0, hm⟩, 1)⟩
  have hopt : a * totalCT p s h σ / S ≤ optTotal p s := le_ciInf hsched
  rw [div_le_iff₀ hS] at hopt
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

theorem solution (m : ℕ) (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) (hmono : Monotone s) :
    PoAFEq s 1 ((∑ i, s i) / s ⟨0, by omega⟩) := by
  have hfil : ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < 1), s i = s ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro b hb hne
      exfalso; simp only [mem_filter, mem_univ, true_and] at hb
      exact hne (Fin.ext (by simp; omega))
    · intro h; exfalso; exact h (by simp)
  have hcs : ∀ i, (2 * ((1 : ℕ) : ℝ) - 1) * s i ≤ ∑ i, s i := by
    intro i; norm_num
    exact single_le_sum (fun j _ => (hs j).le) (mem_univ i)
  have h1 := upperF m 1 s le_rfl (by omega) hs hcs
  have h2 := lowerF_aux m 1 s le_rfl (by omega) hs hmono
  rw [hfil] at h1 h2
  exact ⟨h1, h2⟩
