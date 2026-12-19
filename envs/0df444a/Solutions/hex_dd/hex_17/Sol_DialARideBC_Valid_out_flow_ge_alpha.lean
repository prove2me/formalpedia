-- Prove2me | solution 1 for DialARideBC.Valid.out_flow_ge_alpha
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:55:21.383824+00:00
-- url     : https://prove2.me/submissions/7344c628-cdde-4185-a1dc-653850135340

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


lemma arcs_cons_le (S : Finset ℕ) (c : ℕ) (r : List ℕ) :
    (arcs (c :: r)).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) ≤ (arcs r).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) + 1 ∧
    (c ∉ S → (arcs (c :: r)).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) = (arcs r).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) := by
  cases r with
  | nil => simp [arcs]
  | cons d t =>
    rw [arcs_cons_cons]
    by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;> simp [List.countP_cons, hc, hd]

lemma arc_break (S : Finset ℕ) (a b : ℕ) (ha : a ∈ S) (hb : b ∉ S) (q : List ℕ)
    (hq : 0 < q.countP (fun v => decide (v ∈ S))) : ∀ p : List ℕ,
    (arcs (p ++ a :: b :: q)).countP (fun x => decide (x.1 ∈ S ∧ x.2 ∈ S)) + 2 ≤ (p ++ a :: b :: q).countP (fun v => decide (v ∈ S))
  | [] => by
      have h := arc_count S (b :: q)
      have hq' : 0 < (b :: q).countP (fun v => decide (v ∈ S)) := by simpa [List.countP_cons, hb] using hq
      rw [List.nil_append, arcs_cons_cons]
      simp only [hq', if_true] at h
      simp [List.countP_cons, hb, ha] at h ⊢
      omega
  | c :: p => by
      have ih := arc_break S a b ha hb q hq p
      have h1 := arcs_cons_le S c (p ++ a :: b :: q)
      simp only [List.cons_append]
      by_cases hc : c ∈ S
      · have := h1.1
        rw [List.countP_cons_of_pos (by simpa using hc)]
        omega
      · have := h1.2 hc
        rw [List.countP_cons_of_neg (by simpa using hc)]
        omega

lemma arcs_mem (a b : ℕ) (q : List ℕ) : ∀ p : List ℕ, (a, b) ∈ arcs (p ++ a :: b :: q)
  | [] => by simp [arcs]
  | c :: p => by
      have ih := arcs_mem a b q p
      cases p with
      | nil => simp [arcs]
      | cons d p' =>
        simp only [List.cons_append] at ih ⊢
        rw [arcs_cons_cons]
        exact List.mem_cons_of_mem _ ih

lemma cnt_full (n : ℕ) (S : Finset ℕ) (hS : S ⊆ PD n) (r : List ℕ) :
    (fullPath n r).countP (fun v => decide (v ∈ S)) = r.countP (fun v => decide (v ∈ S)) := by
  have h0 : (0 ∈ S) = False := by
    simp only [eq_iff_iff, iff_false]; intro h
    have := hS h; simp only [PD, Finset.mem_Icc] at this; omega
  have h1 : (2*n+1 ∈ S) = False := by
    simp only [eq_iff_iff, iff_false]; intro h
    have := hS h; simp only [PD, Finset.mem_Icc] at this; omega
  simp only [fullPath, List.countP_cons, List.countP_append]
  simp [h0, h1]

lemma sumM {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (S : Finset ℕ) (hS : S ⊆ PD n) :
    ∑ k, (((fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) : ℕ) : ℝ) = S.card := by
  classical
  have hMr : ∀ k, (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) = (S.filter (fun v => v ∈ s.route k)).card := by
    intro k
    have hnd := s.nodup k
    rw [cnt_full n S hS, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    tauto
  have : ∑ k, (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) = S.card := by
    simp only [hMr, Finset.card_filter]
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

lemma per_arcs {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (S : Finset ℕ) (k : K) :
    (∑ i ∈ S, ∑ j ∈ S, s.xk k i j) ≤
      (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ) :=
  card_le_arcs S _

lemma per_route {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (S : Finset ℕ) (k : K) :
    (∑ i ∈ S, ∑ j ∈ S, s.xk k i j) + (if 0 < (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) then (1:ℝ) else 0)
      ≤ (((fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) : ℕ) : ℝ) := by
  have h1 := per_arcs s S k
  have h2 := arc_count S (fullPath n (s.route k))
  split_ifs at h2 ⊢ with hp
  · have : (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ) + 1 ≤ (((fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  · have : (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ) ≤ (((fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith

lemma xset_eq {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (S : Finset ℕ) :
    xset s.x S = ∑ k, ∑ i ∈ S, ∑ j ∈ S, s.xk k i j := by
  simp only [xset, Solution.x]
  have : ∀ i : ℕ, ∑ j ∈ S, ∑ k, s.xk k i j = ∑ k, ∑ j ∈ S, s.xk k i j :=
    fun i => Finset.sum_comm
  simp only [this]
  exact Finset.sum_comm

lemma xk_nonneg {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (k : K) (i j : ℕ) :
    0 ≤ s.xk k i j := by
  unfold Solution.xk; split_ifs <;> norm_num

lemma x_nonneg {n : ℕ} {K : Type} [Fintype K] {I : Instance n K} (s : Solution I) (i j : ℕ) :
    0 ≤ s.x i j := Finset.sum_nonneg (fun k _ => xk_nonneg s k i j)

theorem key {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (u : ℕ) (hu : u ∈ P n) (T H : Finset ℕ) (hT : T ⊆ PD n) (hiT : u ∈ T ∧ n + u ∈ T)
    (hHT : H ∩ T = {u}) (htight : xset s.x T = (T.card : ℝ) - 1) :
    ∃ j ∈ N n \ H, 1 ≤ s.x u j := by
  classical
  have huPD : u ∈ PD n := hT hiT.1
  have hu' := hu
  simp only [P, Finset.mem_Icc] at hu'
  obtain ⟨k0, hk0, _⟩ := s.served u huPD
  have hn0 : n + u ∈ s.route k0 := (s.pairing u hu k0).1 hk0
  have hprec := s.precedence u hu k0 hk0
  have hnd := s.nodup k0
  obtain ⟨r1, r2, hr⟩ := List.append_of_mem hk0
  rw [hr] at hn0 hprec hnd
  have hu1 : u ∉ r1 := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 u h u (List.mem_cons_self) rfl
  have hu2 : u ∉ r2 := by
    have := (List.nodup_append.1 hnd).2.1
    exact (List.nodup_cons.1 this).1
  have hn2 : n + u ∈ r2 := by
    simp only [List.mem_append, List.mem_cons] at hn0
    rcases hn0 with h | h | h
    · exfalso
      have e1 : (r1 ++ u :: r2).idxOf (n+u) = r1.idxOf (n+u) := List.idxOf_append_of_mem h
      have e2 : (r1 ++ u :: r2).idxOf u = r1.length := by
        rw [List.idxOf_append_of_notMem hu1]; simp
      have := List.idxOf_lt_length_iff.2 h
      omega
    · exfalso; omega
    · exact h
  cases r2 with
  | nil => simp at hn2
  | cons b q' =>
    have hw : fullPath n (s.route k0) = (0 :: r1) ++ u :: b :: (q' ++ [2*n+1]) := by
      simp [fullPath, hr]
    have harc : (u, b) ∈ arcs (fullPath n (s.route k0)) := by
      rw [hw]; exact arcs_mem u b _ _
    have hxk : s.xk k0 u b = 1 := by simp [Solution.xk, harc]
    by_cases hbT : b ∈ T
    · refine ⟨b, ?_, ?_⟩
      · have hbPD := hT hbT
        simp only [Finset.mem_sdiff, N, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · simp only [PD, Finset.mem_Icc] at hbPD; omega
        · intro hbH
          have : b ∈ H ∩ T := Finset.mem_inter.2 ⟨hbH, hbT⟩
          rw [hHT] at this
          have hbu : b = u := by simpa using this
          exact hu2 (hbu ▸ List.mem_cons_self)
      · calc (1:ℝ) = s.xk k0 u b := hxk.symm
          _ ≤ s.x u b := Finset.single_le_sum (f := fun k => s.xk k u b) (fun k _ => xk_nonneg s k u b) (Finset.mem_univ k0)
    · exfalso
      have hq : 0 < (q' ++ [2*n+1]).countP (fun v => decide (v ∈ T)) := by
        rw [List.countP_pos_iff]
        refine ⟨n + u, ?_, by simpa using hiT.2⟩
        have : n + u ≠ b := fun h => hbT (h ▸ hiT.2)
        have h2 := hn2
        simp only [List.mem_cons] at h2
        rcases h2 with h | h
        · exact absurd h this
        · exact List.mem_append_left _ h
      have hbr := arc_break T u b hiT.1 hbT _ hq (0 :: r1)
      rw [← hw] at hbr
      have hM2 : (2:ℝ) ≤ (((fullPath n (s.route k0)).countP (fun v => decide (v ∈ T)) : ℕ) : ℝ) -
          (((arcs (fullPath n (s.route k0))).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)) : ℕ) : ℝ) := by
        have : (((arcs (fullPath n (s.route k0))).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)) : ℕ) : ℝ) + 2 ≤ (((fullPath n (s.route k0)).countP (fun v => decide (v ∈ T)) : ℕ) : ℝ) := by
          exact_mod_cast hbr
        linarith
      have hk0pos : 0 < (fullPath n (s.route k0)).countP (fun v => decide (v ∈ T)) := by
        have : (0:ℝ) < (((fullPath n (s.route k0)).countP (fun v => decide (v ∈ T)) : ℕ) : ℝ) := by
          have := Nat.cast_nonneg (α := ℝ) ((arcs (fullPath n (s.route k0))).countP (fun a => decide (a.1 ∈ T ∧ a.2 ∈ T)))
          linarith
        exact_mod_cast this
      have hg : ∀ k, (∑ i ∈ T, ∑ j ∈ T, s.xk k i j) + (if 0 < (fullPath n (s.route k)).countP (fun v => decide (v ∈ T)) then (1:ℝ) else 0)
          + (if k = k0 then 1 else 0) ≤ (((fullPath n (s.route k)).countP (fun v => decide (v ∈ T)) : ℕ) : ℝ) := by
        intro k
        by_cases hk : k = k0
        · subst hk
          have h1 := per_arcs s T k
          simp only [hk0pos, if_true]
          linarith
        · have := per_route s T k
          simp only [hk, if_false]
          linarith
      have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hg k)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sumM s T hT, ← xset_eq] at hsum
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
      have hge : (1:ℝ) ≤ ∑ k, (if 0 < (fullPath n (s.route k)).countP (fun v => decide (v ∈ T)) then (1:ℝ) else 0) := by
        calc (1:ℝ) = if 0 < (fullPath n (s.route k0)).countP (fun v => decide (v ∈ T)) then (1:ℝ) else 0 := by simp [hk0pos]
          _ ≤ _ := Finset.single_le_sum (f := fun k => if 0 < (fullPath n (s.route k)).countP (fun v => decide (v ∈ T)) then (1:ℝ) else 0)
                (fun k _ => by positivity) (Finset.mem_univ k0)
      linarith

theorem main {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (m : ℕ) (u : Fin m → ℕ) (hu : Function.Injective u) (huP : ∀ h, u h ∈ P n)
    (H : Finset ℕ) (hH : H ⊆ PD n) (T : Fin m → Finset ℕ) (hT : ∀ h, T h ⊆ PD n)
    (hiT : ∀ h, u h ∈ T h ∧ n + u h ∈ T h) (hHT : ∀ h, H ∩ T h = {u h}) :
    ((Finset.univ.filter fun h => xset s.x (T h) = ((T h).card : ℝ) - 1).card : ℝ) ≤ xOut n s.x H := by
  classical
  set F := Finset.univ.filter (fun h : Fin m => xset s.x (T h) = ((T h).card : ℝ) - 1) with hF
  have hch : ∀ h ∈ F, ∃ j ∈ N n \ H, 1 ≤ s.x (u h) j := fun h hh =>
    key I s (u h) (huP h) (T h) H (hT h) (hiT h) (hHT h) (Finset.mem_filter.1 hh).2
  choose! j hj1 hj2 using hch
  have hg : ∀ h ∈ F, 1 ≤ ∑ j' ∈ N n \ H, s.x (u h) j' := fun h hh =>
    le_trans (hj2 h hh) (Finset.single_le_sum (f := fun j' => s.x (u h) j') (fun _ _ => x_nonneg s _ _) (hj1 h hh))
  have huH : ∀ h, u h ∈ H := fun h => by
    have : u h ∈ H ∩ T h := by rw [hHT h]; simp
    exact (Finset.mem_inter.1 this).1
  unfold xOut
  calc (F.card : ℝ) = ∑ i ∈ F.image u, (1:ℝ) := by
        rw [Finset.sum_const, Finset.card_image_of_injective _ hu]; simp
    _ ≤ ∑ i ∈ F.image u, ∑ j' ∈ N n \ H, s.x i j' := Finset.sum_le_sum (fun i hi => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hi
        exact hg h hh)
    _ ≤ ∑ i ∈ H, ∑ j' ∈ N n \ H, s.x i j' := Finset.sum_le_sum_of_subset_of_nonneg
        (by intro i hi; obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hi; exact huH h)
        (fun i _ _ => Finset.sum_nonneg (fun j' _ => x_nonneg s _ _))

end DialARideBC.Valid

theorem solution {n : ℕ} {K : Type} [Fintype K] (I : DialARideBC.Valid.Instance n K) (s : DialARideBC.Valid.Solution I)
    (m : ℕ) (u : Fin m → ℕ) (hu : Function.Injective u) (huP : ∀ h, u h ∈ DialARideBC.Valid.P n)
    (H : Finset ℕ) (hH : H ⊆ DialARideBC.Valid.PD n) (T : Fin m → Finset ℕ) (hT : ∀ h, T h ⊆ DialARideBC.Valid.PD n)
    (hiT : ∀ h, u h ∈ T h ∧ n + u h ∈ T h) (hHT : ∀ h, H ∩ T h = {u h}) :
    ((Finset.univ.filter fun h => DialARideBC.Valid.xset s.x (T h) = ((T h).card : ℝ) - 1).card : ℝ) ≤ DialARideBC.Valid.xOut n s.x H :=
  DialARideBC.Valid.main I s m u hu huP H hH T hT hiT hHT
