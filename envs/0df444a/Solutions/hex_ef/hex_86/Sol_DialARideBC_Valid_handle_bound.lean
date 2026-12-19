-- Prove2me | solution 1 for DialARideBC.Valid.handle_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:58:06.867193+00:00
-- url     : https://prove2.me/submissions/ce6c6967-16f9-4715-b420-7b0e29110b3c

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


lemma arcs_append (l : List ℕ) (a : ℕ) (t : List ℕ) :
    arcs (l ++ a :: t) = arcs (l ++ [a]) ++ arcs (a :: t) := by
  induction l with
  | nil => simp [arcs]
  | cons x l ih =>
    cases l with
    | nil => simp [arcs]
    | cons y l' =>
      simp only [List.cons_append] at ih ⊢
      rw [arcs_cons_cons, arcs_cons_cons, ih]
      simp

lemma count_split (L : List (ℕ × ℕ)) (S : Finset ℕ) :
    L.countP (fun p => decide (p.1 ∈ S)) =
      L.countP (fun p => decide (p.1 ∈ S ∧ p.2 ∈ S)) + L.countP (fun p => decide (p.1 ∈ S ∧ p.2 ∉ S)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [List.countP_cons, h1, h2, ih] <;> omega

lemma out_count (S : Finset ℕ) (z : ℕ) (hz : z ∉ S) : ∀ (t : List ℕ) (a : ℕ),
    (a :: (t ++ [z])).countP (fun v => decide (v ∈ S)) =
      (arcs (a :: (t ++ [z]))).countP (fun p => decide (p.1 ∈ S))
  | [], a => by by_cases h : a ∈ S <;> simp [arcs, h, hz]
  | b :: t, a => by
      have ih := out_count S z hz t b
      rw [List.cons_append, arcs_cons_cons]
      simp only [List.countP_cons] at ih ⊢
      rw [ih]

open Classical in
lemma card_le_ex (H : Finset ℕ) (L : List (ℕ × ℕ)) :
    (H.filter (fun i => ∃ j, j ∉ H ∧ (i, j) ∈ L)).card ≤
      L.countP (fun p => decide (p.1 ∈ H ∧ p.2 ∉ H)) := by
  classical
  have h2 : H.filter (fun i => ∃ j, j ∉ H ∧ (i, j) ∈ L) ⊆
      ((L.filter (fun p => decide (p.1 ∈ H ∧ p.2 ∉ H))).map Prod.fst).toFinset := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiH, j, hj, hm⟩ := hi
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(i, j), ⟨hm, hiH, hj⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card h2
    _ ≤ ((L.filter (fun p => decide (p.1 ∈ H ∧ p.2 ∉ H))).map Prod.fst).length := List.toFinset_card_le _
    _ = _ := by rw [List.length_map]; exact List.countP_eq_length_filter.symm

lemma succ_in (T : Finset ℕ) (w : List ℕ) (u v : ℕ) (hnd : w.Nodup) (hu : u ∈ w) (hv : v ∈ w)
    (hlt : w.idxOf u < w.idxOf v) (huT : u ∈ T) (hvT : v ∈ T) :
    ∃ j, j ≠ u ∧ (u, j) ∈ arcs w ∧ (j ∈ T ∨
      (arcs w).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)) + 2 ≤ w.countP (fun x => decide (x ∈ T))) := by
  classical
  obtain ⟨w1, w', rfl⟩ := List.append_of_mem hu
  have hnd' := List.nodup_append.1 hnd
  have hu1 : u ∉ w1 := fun h => hnd'.2.2 u h u (List.mem_cons_self) rfl
  have hidu : (w1 ++ u :: w').idxOf u = w1.length := by
    rw [List.idxOf_append_of_notMem hu1]; simp
  have hvw' : v ∈ w' := by
    rcases List.mem_append.1 hv with h | h
    · exfalso
      have := List.idxOf_lt_length_of_mem h
      rw [List.idxOf_append_of_mem h] at hlt
      omega
    · rcases List.mem_cons.1 h with h | h
      · subst h; omega
      · exact h
  cases w' with
  | nil => simp at hvw'
  | cons j w2 =>
    have hju : j ≠ u := by
      intro h; subst h
      have := hnd'.2.1
      simp at this
    refine ⟨j, hju, ?_, ?_⟩
    · rw [arcs_append]
      simp [arcs]
    · by_cases hj : j ∈ T
      · exact Or.inl hj
      · right
        have hv2 : v ∈ w2 := by
          rcases List.mem_cons.1 hvw' with h | h
          · subst h; exact absurd hvT hj
          · exact h
        rw [arcs_append]
        have a1 := arc_count T (w1 ++ [u])
        have a2 := arc_count T (j :: w2)
        have e1 : (u :: j :: w2) = [u] ++ (j :: w2) := rfl
        simp only [List.countP_append, List.countP_cons, List.countP_nil] at a1 a2 ⊢
        have c1 : 0 < (List.countP (fun v => decide (v ∈ T)) w1) + (if u ∈ T then 1 else 0) := by
          simp [huT]
        have c2 : 0 < w2.countP (fun v => decide (v ∈ T)) := by
          rw [List.countP_pos_iff]; exact ⟨v, hv2, by simpa using hvT⟩
        have hnd3 : (arcs (u :: j :: w2)).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T))
            = (arcs (j :: w2)).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)) := by
          rw [arcs_cons_cons]; simp [List.countP_cons, hj]
        rw [hnd3]
        simp only [hj, huT, decide_true, decide_false, Bool.false_eq_true, if_false, if_true, if_pos, if_neg, not_false_eq_true] at a1 a2 c1 ⊢
        split_ifs at a1 a2 c1 ⊢ <;> omega

lemma fullPath_nodup {n : ℕ} {K : Type} {I : Instance n K} (s : Solution I) (k : K) :
    (fullPath n (s.route k)).Nodup := by
  have h0 : 0 ∉ s.route k := fun h => by
    have := s.sub k 0 h; simp [PD] at this
  have h1 : 2 * n + 1 ∉ s.route k := fun h => by
    have := s.sub k _ h; simp [PD] at this
  have := s.nodup k
  simp [fullPath, List.nodup_cons, List.nodup_append, this, h0]
  intro a ha h; subst h; exact h1 ha

lemma idx_full (n : ℕ) (r : List ℕ) (x : ℕ) (hx : x ∈ r) (hx0 : x ≠ 0) :
    (fullPath n r).idxOf x = r.idxOf x + 1 := by
  simp [fullPath, List.idxOf_cons, hx0, List.idxOf_append_of_mem hx]
  have h : (0 == x) = false := by simpa using hx0.symm
  simp [h]

lemma cnt_eq {n : ℕ} {K : Type} {I : Instance n K} (s : Solution I)
    (S : Finset ℕ) (hS : S ⊆ PD n) (k : K) :
    (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) = (S.filter (fun v => v ∈ s.route k)).card := by
  classical
  have hS0 : ∀ v ∈ S, v ≠ 0 ∧ v ≠ 2 * n + 1 := by
    intro v hv
    have := hS hv
    simp only [PD, Finset.mem_Icc] at this
    omega
  have hnd := s.nodup k
  have : (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) = ((s.route k).countP (fun v => decide (v ∈ S))) := by
    simp only [fullPath, List.countP_cons, List.countP_append]
    have h0 : (0 ∈ S) = False := by
      simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 0 h).1 rfl
    have h1 : (2*n+1 ∈ S) = False := by
      simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 _ h).2 rfl
    simp [h0, h1]
  rw [this, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  tauto

lemma sum_cnt {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I)
    (S : Finset ℕ) (hS : S ⊆ PD n) :
    ∑ k, (((fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) : ℕ) : ℝ) = S.card := by
  classical
  have : ∑ k, (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) = S.card := by
    simp only [cnt_eq s S hS, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones S]
    apply Finset.sum_congr rfl
    intro v hv
    have := s.served v (hS hv)
    obtain ⟨k, hk, hu⟩ := this
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      have : v ∉ s.route j := fun h => hj (hu j h)
      simp [this]
    · simp
  exact_mod_cast this

lemma xset_eq {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (S : Finset ℕ) :
    xset s.x S = ∑ k, ∑ i ∈ S, ∑ j ∈ S, s.xk k i j := by
  simp only [xset, Solution.x]
  have : ∀ i : ℕ, ∑ j ∈ S, ∑ k, s.xk k i j = ∑ k, ∑ j ∈ S, s.xk k i j :=
    fun i => Finset.sum_comm
  simp only [this]
  exact Finset.sum_comm

lemma xk_le {n : ℕ} {K : Type} {I : Instance n K} (s : Solution I) (S : Finset ℕ) (k : K) :
    ∑ i ∈ S, ∑ j ∈ S, s.xk k i j ≤
      ((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℝ) := by
  classical
  have h1 := card_le_arcs S (arcs (fullPath n (s.route k)))
  simpa only [Solution.xk] using h1

lemma strict_bound {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I)
    (S : Finset ℕ) (hS : S ⊆ PD n) (k0 : K)
    (h0 : (arcs (fullPath n (s.route k0))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) + 2 ≤
      (fullPath n (s.route k0)).countP (fun v => decide (v ∈ S))) :
    xset s.x S ≤ (S.card : ℝ) - 2 := by
  classical
  set M : K → ℕ := fun k => (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) with hM
  have hsum := sum_cnt s S hS
  have hper : ∀ k, (∑ i ∈ S, ∑ j ∈ S, s.xk k i j) + (if 0 < M k then (1:ℝ) else 0) ≤
      (M k : ℝ) - (if k = k0 then 1 else 0) := by
    intro k
    have h1 := xk_le s S k
    have h2 := arc_count S (fullPath n (s.route k))
    have h2' : (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ)
        + (if 0 < M k then (1:ℝ) else 0) ≤ M k := by
      have : ((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)))
          + (if 0 < M k then 1 else 0) ≤ M k := by
        simpa [hM] using h2
      split_ifs at this ⊢ <;> push_cast <;> [skip; skip] <;> exact_mod_cast this
    by_cases hk : k = k0
    · subst hk
      have h3 : (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ) + 2 ≤ M k := by
        exact_mod_cast h0
      have hp : 0 < M k := by simp only [hM]; omega
      simp only [hp, if_true]
      linarith
    · simp only [hk, if_false]
      linarith
  have hge : (1:ℝ) ≤ ∑ k, (if 0 < M k then (1:ℝ) else 0) := by
    have hk0M : 0 < M k0 := by simp only [hM]; omega
    calc (1:ℝ) = if 0 < M k0 then (1:ℝ) else 0 := by simp [hk0M]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if 0 < M k then (1:ℝ) else 0)
            (fun k _ => by positivity) (Finset.mem_univ k0)
  have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hper k)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← xset_eq, hsum] at this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  linarith

theorem main {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (m : ℕ) (u : Fin m → ℕ) (hu : Function.Injective u) (huP : ∀ h, u h ∈ P n)
    (H : Finset ℕ) (hH : H ⊆ PD n) (T : Fin m → Finset ℕ) (hT : ∀ h, T h ⊆ PD n)
    (hiT : ∀ h, u h ∈ T h ∧ n + u h ∈ T h) (hHT : ∀ h, H ∩ T h = {u h}) :
    xset s.x H ≤ (H.card : ℝ) - ((Finset.univ.filter fun h => xset s.x (T h) = ((T h).card : ℝ) - 1).card : ℝ) := by
  classical
  have hz : 2 * n + 1 ∉ H := by
    intro h; have := hH h; simp [PD] at this
  -- per-vehicle identity
  have hB : ∀ k, (arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∈ H))
      + (arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∉ H))
      = (fullPath n (s.route k)).countP (fun v => decide (v ∈ H)) := by
    intro k
    have h1 := out_count H (2 * n + 1) hz (s.route k) 0
    have h2 := count_split (arcs (fullPath n (s.route k))) H
    have e : fullPath n (s.route k) = 0 :: (s.route k ++ [2 * n + 1]) := rfl
    rw [e] at h2 ⊢
    omega
  have hA : xset s.x H ≤ ∑ k, ((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∈ H)) : ℝ) := by
    rw [xset_eq]
    exact Finset.sum_le_sum (fun k _ => xk_le s H k)
  have hsum := sum_cnt s H hH
  -- tight => exiting arc
  set Tt := Finset.univ.filter fun h => xset s.x (T h) = ((T h).card : ℝ) - 1 with hTt
  have key : ∀ h ∈ Tt, ∃ k j, j ∉ H ∧ (u h, j) ∈ arcs (fullPath n (s.route k)) := by
    intro h hh
    have htight : xset s.x (T h) = ((T h).card : ℝ) - 1 := (Finset.mem_filter.1 hh).2
    have huPD : u h ∈ PD n := by
      have := huP h; simp only [P, PD, Finset.mem_Icc] at this ⊢; omega
    obtain ⟨k, hk, _⟩ := s.served (u h) huPD
    have hk2 : n + u h ∈ s.route k := (s.pairing (u h) (huP h) k).1 hk
    have hprec := s.precedence (u h) (huP h) k hk
    have hu0 : u h ≠ 0 := by
      have := huP h; simp only [P, Finset.mem_Icc] at this; omega
    have hv0 : n + u h ≠ 0 := by
      have := huP h; simp only [P, Finset.mem_Icc] at this; omega
    have hmem : ∀ x, x ∈ s.route k → x ∈ fullPath n (s.route k) := by
      intro x hx; simp [fullPath, hx]
    obtain ⟨j, hju, harc, hj⟩ := succ_in (T h) (fullPath n (s.route k)) (u h) (n + u h)
      (fullPath_nodup s k) (hmem _ hk) (hmem _ hk2)
      (by rw [idx_full n _ _ hk hu0, idx_full n _ _ hk2 hv0]; omega)
      (hiT h).1 (hiT h).2
    refine ⟨k, j, ?_, harc⟩
    rcases hj with hj | hj
    · intro hjH
      have : j ∈ H ∩ T h := Finset.mem_inter.2 ⟨hjH, hj⟩
      rw [hHT h] at this
      exact hju (Finset.mem_singleton.1 this)
    · exfalso
      have := strict_bound s (T h) (hT h) k hj
      linarith
  -- count exits
  set Es : K → Finset ℕ := fun k => H.filter (fun i => ∃ j, j ∉ H ∧ (i, j) ∈ arcs (fullPath n (s.route k))) with hEs
  have hsub : Tt.image u ⊆ Finset.univ.biUnion Es := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨k, j, hj, ha⟩ := key h hh
    have huH : u h ∈ H := by
      have : u h ∈ H ∩ T h := by rw [hHT h]; simp
      exact (Finset.mem_inter.1 this).1
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨huH, j, hj, ha⟩⟩
  have hD : Tt.card ≤ ∑ k, (arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∉ H)) := by
    calc Tt.card = (Tt.image u).card := (Finset.card_image_of_injective _ hu).symm
      _ ≤ (Finset.univ.biUnion Es).card := Finset.card_le_card hsub
      _ ≤ ∑ k, (Es k).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun k _ => card_le_ex H _)
  have hD' : (Tt.card : ℝ) ≤ ∑ k, (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∉ H)) : ℕ) : ℝ) := by
    exact_mod_cast hD
  have hBr : ∀ k, (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∈ H)) : ℕ) : ℝ)
      + (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ H ∧ a.2 ∉ H)) : ℕ) : ℝ)
      = (((fullPath n (s.route k)).countP (fun v => decide (v ∈ H)) : ℕ) : ℝ) := by
    intro k; exact_mod_cast hB k
  have hsumB := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hBr k)
  rw [Finset.sum_add_distrib, hsum] at hsumB
  linarith

end DialARideBC.Valid

theorem solution {n : ℕ} {K : Type} [Fintype K] (I : DialARideBC.Valid.Instance n K) (s : DialARideBC.Valid.Solution I)
    (m : ℕ) (u : Fin m → ℕ) (hu : Function.Injective u) (huP : ∀ h, u h ∈ DialARideBC.Valid.P n)
    (H : Finset ℕ) (hH : H ⊆ DialARideBC.Valid.PD n) (T : Fin m → Finset ℕ) (hT : ∀ h, T h ⊆ DialARideBC.Valid.PD n)
    (hiT : ∀ h, u h ∈ T h ∧ n + u h ∈ T h) (hHT : ∀ h, H ∩ T h = {u h}) :
    DialARideBC.Valid.xset s.x H ≤ (H.card : ℝ) - ((Finset.univ.filter fun h => DialARideBC.Valid.xset s.x (T h) = ((T h).card : ℝ) - 1).card : ℝ) :=
  DialARideBC.Valid.main I s m u hu huP H hH T hT hiT hHT
