-- Prove2me | solution 1 for DialARideBC.Valid.tight_tooth_path
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:57:14.694955+00:00
-- url     : https://prove2.me/submissions/70ebb9c7-ce10-4c8e-a380-14aedc392223

import Mathlib
import Definitions.hex_53.hex_ab.Def_DialARideBC_Valid_Model
set_option autoImplicit false
namespace DialARideBC.Valid

lemma arcs_cons_cons (a b : ℕ) (t : List ℕ) : arcs (a :: b :: t) = (a, b) :: arcs (b :: t) := by
  simp [arcs]

lemma arc_count (S : Finset ℕ) : ∀ (w : List ℕ),
    ((arcs w).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + (if w.countP (fun v => decide (v ∈ S)) > 0 then 1 else 0)
      ≤ w.countP (fun v => decide (v ∈ S))
  | [] => by simp [arcs]
  | [a] => by
      by_cases h : a ∈ S <;> simp [arcs, h]
  | a :: b :: t => by
      have ih := arc_count S (b :: t)
      rw [arcs_cons_cons]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp_all [List.countP_cons] <;> omega

lemma card_le_arcs (S : Finset ℕ) (L : List (ℕ × ℕ)) :
    ∑ i ∈ S, ∑ j ∈ S, (if (i, j) ∈ L then (1:ℝ) else 0)
      ≤ (L.countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℝ) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, (if (i, j) ∈ L then (1:ℝ) else 0)
      = (((S ×ˢ S).filter (fun p => p ∈ L)).card : ℝ) := by
    rw [Finset.card_filter, ← Finset.sum_product']
    push_cast; rfl
  rw [h1]
  have h2 : ((S ×ˢ S).filter (fun p => p ∈ L)) ⊆ (L.filter (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp [hp.2, hp.1.1, hp.1.2]
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le (L.filter (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)))
  rw [List.countP_eq_length_filter]
  exact_mod_cast h3.trans h4

lemma contig (S : Finset ℕ) : ∀ (r : List ℕ),
    ((arcs r).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + 1 = r.countP (fun v => decide (v ∈ S)) →
    ∀ a ∈ arcs (r.filter (fun v => decide (v ∈ S))), a ∈ arcs r
  | [] => by simp [arcs]
  | [a] => by
      intro _ b hb
      by_cases h : a ∈ S <;> simp [arcs, h] at hb
  | a :: b :: t => by
      intro hc
      have ac := arc_count S (b :: t)
      have ih := contig S (b :: t)
      rw [arcs_cons_cons] at hc ⊢
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have hc' : ((arcs (b :: t)).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + 1
            = (b :: t).countP (fun v => decide (v ∈ S)) := by
          simp [List.countP_cons, ha, hb] at hc
          rw [List.countP_cons] at *
          simp [hb] at *
          omega
        have := ih hc'
        intro c hc2
        have e : (a :: b :: t).filter (fun v => decide (v ∈ S)) = a :: (b :: t).filter (fun v => decide (v ∈ S)) := by
          simp [List.filter_cons, ha]
        rw [e] at hc2
        have e2 : (b :: t).filter (fun v => decide (v ∈ S)) = b :: t.filter (fun v => decide (v ∈ S)) := by
          simp [List.filter_cons, hb]
        rw [e2] at hc2 this
        rw [arcs_cons_cons] at hc2
        rcases List.mem_cons.1 hc2 with h | h
        · exact List.mem_cons.2 (Or.inl h)
        · exact List.mem_cons.2 (Or.inr (this c h))
      · have h0 : (b :: t).countP (fun v => decide (v ∈ S)) = 0 := by
          simp [List.countP_cons, ha, hb] at hc
          by_contra hne
          have hp : (b :: t).countP (fun v => decide (v ∈ S)) > 0 := Nat.pos_of_ne_zero hne
          rw [if_pos hp] at ac
          have hb' : ¬ b ∈ S := hb
          simp [List.countP_cons, hb'] at ac hp
          omega
        have e : (a :: b :: t).filter (fun v => decide (v ∈ S)) = [a] := by
          have : (b :: t).filter (fun v => decide (v ∈ S)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            have := List.countP_eq_zero.1 h0 x hx
            simpa using this
          simp [List.filter_cons, ha, this]
        rw [e]; intro c hc2; simp [arcs] at hc2
      · have hc' : ((arcs (b :: t)).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + 1
            = (b :: t).countP (fun v => decide (v ∈ S)) := by
          simp [List.countP_cons, ha, hb] at hc ⊢
          omega
        intro c hc2
        have := ih hc'
        have e : (a :: b :: t).filter (fun v => decide (v ∈ S)) = (b :: t).filter (fun v => decide (v ∈ S)) := by
          simp [List.filter_cons, ha]
        rw [e] at hc2
        exact List.mem_cons.2 (Or.inr (this c hc2))
      · have hc' : ((arcs (b :: t)).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + 1
            = (b :: t).countP (fun v => decide (v ∈ S)) := by
          simp [List.countP_cons, ha, hb] at hc ⊢
          omega
        intro c hc2
        have := ih hc'
        have e : (a :: b :: t).filter (fun v => decide (v ∈ S)) = (b :: t).filter (fun v => decide (v ∈ S)) := by
          simp [List.filter_cons, ha]
        rw [e] at hc2
        exact List.mem_cons.2 (Or.inr (this c hc2))


lemma last_ne {l : List ℕ} {i m : ℕ} (hnd : l.Nodup) (A B : List ℕ) (h : l = A ++ i :: B) (hm : m ∈ B) :
    l.getLast? ≠ some i := by
  subst h
  intro hl
  have hB : B ≠ [] := List.ne_nil_of_mem hm
  have : (A ++ i :: B).getLast? = B.getLast? := by
    have : A ++ i :: B = (A ++ [i]) ++ B := by simp
    rw [this, List.getLast?_append]
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (show B.getLast? ≠ none by simpa using hB)
    rw [hb]; rfl
  rw [this] at hl
  have hi : i ∈ B := List.mem_of_getLast? hl
  have := (List.nodup_append.1 hnd).2.1
  simp [List.nodup_append, List.nodup_cons] at hnd
  tauto

theorem main {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (i : ℕ) (hi : i ∈ P n) (T : Finset ℕ) (hT : T ⊆ PD n) (hiT : i ∈ T) (hniT : n + i ∈ T)
    (htight : xset s.x T = (T.card : ℝ) - 1) :
    ∃ w : List ℕ, w.Nodup ∧ w.toFinset = T ∧ (∀ a ∈ arcs w, s.x a.1 a.2 = 1) ∧
      w.getLast? ≠ some i := by
  classical
  have hS0 : ∀ v ∈ T, v ≠ 0 ∧ v ≠ 2 * n + 1 := by
    intro v hv
    have := hT hv
    simp only [PD, Finset.mem_Icc] at this
    omega
  set M : K → ℕ := fun k => (fullPath n (s.route k)).countP (fun v => decide (v ∈ T)) with hM
  have hMr : ∀ k, M k = (T.filter (fun v => v ∈ s.route k)).card := by
    intro k
    have hnd := s.nodup k
    have : M k = ((s.route k).countP (fun v => decide (v ∈ T))) := by
      simp only [hM, fullPath, List.countP_cons, List.countP_append]
      have h0 : (0 ∈ T) = False := by
        simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 0 h).1 rfl
      have h1 : (2*n+1 ∈ T) = False := by
        simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 _ h).2 rfl
      simp [h0, h1]
    rw [this, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    tauto
  have hsum : ∑ k, (M k : ℝ) = T.card := by
    have : ∑ k, M k = T.card := by
      simp only [hMr, Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Finset.card_eq_sum_ones T]
      apply Finset.sum_congr rfl
      intro v hv
      have := s.served v (hT hv)
      obtain ⟨k, hk, hu⟩ := this
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj
        have : v ∉ s.route j := fun h => hj (hu j h)
        simp [this]
      · simp
    exact_mod_cast this
  set C : K → ℕ := fun k => (arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)) with hC
  set c : K → ℝ := fun k => ∑ i ∈ T, ∑ j ∈ T, s.xk k i j with hcdef
  have hc1 : ∀ k, c k ≤ C k := fun k => card_le_arcs T _
  have hC1 : ∀ k, C k + (if 0 < M k then 1 else 0) ≤ M k := by
    intro k
    have := arc_count T (fullPath n (s.route k))
    simpa [hM, hC] using this
  have hx : xset s.x T = ∑ k, c k := by
    simp only [xset, Solution.x, hcdef]
    have : ∀ i : ℕ, ∑ j ∈ T, ∑ k, s.xk k i j = ∑ k, ∑ j ∈ T, s.xk k i j :=
      fun i => Finset.sum_comm
    simp only [this]
    exact Finset.sum_comm
  set f : K → ℝ := fun k => if 0 < M k then (1:ℝ) else 0 with hf
  have hper : ∀ k, c k + f k ≤ M k := by
    intro k
    have h1 := hc1 k
    have h2 := hC1 k
    have h3 : ((C k : ℕ) : ℝ) + f k ≤ M k := by
      simp only [hf]
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
    linarith
  obtain ⟨k0, hk0, hu0⟩ := s.served i (hT hiT)
  have hk0M : 0 < M k0 := by
    rw [hMr]; exact Finset.card_pos.2 ⟨i, by simp [hiT, hk0]⟩
  have hf0 : f k0 = 1 := by simp [hf, hk0M]
  have hge : (1:ℝ) ≤ ∑ k, f k := by
    calc (1:ℝ) = f k0 := hf0.symm
      _ ≤ _ := Finset.single_le_sum (f := f) (fun k _ => by simp only [hf]; split_ifs <;> norm_num) (Finset.mem_univ k0)
  have hz : ∑ k, (M k - c k - f k) = 1 - ∑ k, f k := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, ← hx, htight]; ring
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ M k - c k - f k := fun k _ => by linarith [hper k]
  have hle : ∑ k, (M k - c k - f k) ≤ 0 := by rw [hz]; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hle (Finset.sum_nonneg hnn))
  have hsf : ∑ k, f k = 1 := by
    have := Finset.sum_nonneg hnn
    linarith
  -- uniqueness
  have huniq : ∀ k, 0 < M k → k = k0 := by
    intro k hk
    by_contra hne
    have hfk : f k = 1 := by simp [hf, hk]
    have hsub : ({k, k0} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
      (fun j _ _ => by simp only [hf]; split_ifs <;> norm_num)
    rw [Finset.sum_pair hne, hfk, hf0] at this
    linarith
  have hTk : ∀ v ∈ T, v ∈ s.route k0 := by
    intro v hv
    obtain ⟨k, hk, _⟩ := s.served v (hT hv)
    have : 0 < M k := by
      rw [hMr]; exact Finset.card_pos.2 ⟨v, by simp [hv, hk]⟩
    rw [huniq k this] at hk; exact hk
  have hCk0 : C k0 + 1 = M k0 := by
    have h1 := hall k0 (Finset.mem_univ _)
    have h2 := hc1 k0
    have h3 := hC1 k0
    have h4 : (C k0 : ℝ) + 1 ≤ M k0 := by
      have : (C k0 + 1 : ℕ) ≤ M k0 := by simpa [hk0M] using h3
      exact_mod_cast this
    have : (C k0 : ℝ) + 1 = M k0 := by linarith
    exact_mod_cast this
  have hfp : (fullPath n (s.route k0)).filter (fun v => decide (v ∈ T)) = (s.route k0).filter (fun v => decide (v ∈ T)) := by
    have h0 : (0 ∈ T) = False := by
      simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 0 h).1 rfl
    have h1 : (2*n+1 ∈ T) = False := by
      simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 _ h).2 rfl
    simp [fullPath, List.filter_cons, List.filter_append, h0, h1]
  have hnd := s.nodup k0
  refine ⟨(s.route k0).filter (fun v => decide (v ∈ T)), hnd.filter _, ?_, ?_, ?_⟩
  · ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTk v h, h⟩⟩
  · intro a ha
    have hcg := contig T (fullPath n (s.route k0)) hCk0
    rw [hfp] at hcg
    have ha0 := hcg a ha
    have haT : a.1 ∈ T := by
      have := (List.of_mem_zip ha).1
      simpa using (List.mem_filter.1 this).2
    simp only [Solution.x]
    rw [Finset.sum_eq_single k0]
    · simp [Solution.xk, ha0]
    · intro k _ hk
      simp only [Solution.xk]
      rw [if_neg]
      intro hmem
      have h1 : a.1 ∈ fullPath n (s.route k) := (List.of_mem_zip hmem).1
      have h2 : a.1 ∈ s.route k := by
        simp only [fullPath, List.mem_cons, List.mem_append, List.mem_singleton] at h1
        have hh := hS0 _ haT
        rcases h1 with h | h | h
        · exact absurd h hh.1
        · exact h
        · rcases h with h | h
          · exact absurd h hh.2
          · simp at h
      obtain ⟨k', _, hu⟩ := s.served a.1 (hT haT)
      exact hk ((hu k h2).trans (hu k0 (hTk _ haT)).symm)
    · simp
  · -- last
    have hi0 : i ∈ s.route k0 := hTk i hiT
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hi0
    have hn := hnd
    rw [hAB] at hn
    have hnm : n + i ∈ s.route k0 := hTk _ hniT
    have hprec := s.precedence i hi k0 hi0
    have hniB : n + i ∈ B := by
      have hne : n + i ≠ i := by
        have := Finset.mem_Icc.1 hi; omega
      have hm' : n + i ∈ A ++ i :: B := hAB ▸ hnm
      rcases List.mem_append.1 hm' with h | h
      · exfalso
        have hiA : i ∉ A := by
          have := List.nodup_append.1 hn
          intro hh; exact this.2.2 i hh i (List.mem_cons_self) rfl
        have e1 : (s.route k0).idxOf i = A.length := by
          rw [hAB, List.idxOf_append_of_notMem hiA]; simp
        have e2 : (s.route k0).idxOf (n + i) < A.length := by
          rw [hAB, List.idxOf_append_of_mem h]
          exact List.idxOf_lt_length_iff.2 h
        omega
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h hne
        · exact h
    have hfe : (s.route k0).filter (fun v => decide (v ∈ T)) = A.filter (fun v => decide (v ∈ T)) ++ i :: B.filter (fun v => decide (v ∈ T)) := by
      rw [hAB, List.filter_append, List.filter_cons_of_pos (by simpa using hiT)]
    exact last_ne (hnd.filter _) _ _ hfe (List.mem_filter.2 ⟨hniB, by simpa using hniT⟩)

end DialARideBC.Valid

theorem solution {n : ℕ} {K : Type} [Fintype K] (I : DialARideBC.Valid.Instance n K) (s : DialARideBC.Valid.Solution I)
    (i : ℕ) (hi : i ∈ DialARideBC.Valid.P n) (T : Finset ℕ) (hT : T ⊆ DialARideBC.Valid.PD n) (hiT : i ∈ T) (hniT : n + i ∈ T)
    (htight : DialARideBC.Valid.xset s.x T = (T.card : ℝ) - 1) :
    ∃ w : List ℕ, w.Nodup ∧ w.toFinset = T ∧ (∀ a ∈ DialARideBC.Valid.arcs w, s.x a.1 a.2 = 1) ∧
      w.getLast? ≠ some i :=
  DialARideBC.Valid.main I s i hi T hT hiT hniT htight
