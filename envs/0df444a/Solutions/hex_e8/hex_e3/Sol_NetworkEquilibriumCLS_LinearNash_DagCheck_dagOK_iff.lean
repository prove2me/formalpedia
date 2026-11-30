-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.dagOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:27:43.168806+00:00
-- url     : https://prove2.me/submissions/7a861a6b-03d4-4f50-acc1-c520d58b17a5

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem CK_foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (le_max_left a x) (ih _)

theorem CK_foldl_max_ge (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (CK_foldl_max_ge_init l _)
    · exact ih _ hx

theorem CK_foldl_max_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hl y (by simp))) (fun x hx => hl x (by simp [hx]))

theorem CK_rankStep_length (d : NData) (r : List ℕ) : (rankStep d r).length = nV d := by
  simp [rankStep]

theorem CK_rankStep_getD (d : NData) (r : List ℕ) (v : ℕ) (hv : v < nV d) :
    (rankStep d r).getD v 0 = ((List.range (nE d)).map fun e =>
      if eH d e = v then r.getD (eT d e) 0 + 1 else 0).foldl max (r.getD v 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [rankStep, hv])]
  simp [rankStep]

theorem CK_rankStep_getD_out (d : NData) (r : List ℕ) (v : ℕ) (hv : ¬ v < nV d) :
    (rankStep d r).getD v 0 = 0 := by
  rw [List.getD_eq_default _ _ (by simp [rankStep]; omega)]

/-- ranks never decrease. -/
theorem CK_rankStep_ge (d : NData) (r : List ℕ) (hr : r.length = nV d) (v : ℕ) :
    r.getD v 0 ≤ (rankStep d r).getD v 0 := by
  by_cases hv : v < nV d
  · rw [CK_rankStep_getD _ _ _ hv]; exact CK_foldl_max_ge_init _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- Edge relaxation at a fixed point. -/
theorem CK_rankStep_edge (d : NData) (r : List ℕ) (e : ℕ) (he : e < nE d) (hh : eH d e < nV d) :
    r.getD (eT d e) 0 + 1 ≤ (rankStep d r).getD (eH d e) 0 := by
  rw [CK_rankStep_getD _ _ _ hh]
  apply CK_foldl_max_ge
  simp only [List.mem_map, List.mem_range]
  exact ⟨e, he, by simp⟩

theorem CK_eT (G : Network) (e : Fin G.edges) : eT (dataOf G) e.val = (G.tail e).val := by
  simp only [eT]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_eH (G : Network) (e : Fin G.edges) : eH (dataOf G) e.val = (G.head e).val := by
  simp only [eH]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_nE (G : Network) : nE (dataOf G) = G.edges := by simp [nE, dataOf]
theorem CK_nV (G : Network) : nV (dataOf G) = G.vertices := rfl

/-- The order bound `B v = #{u | o u < o v}`. -/
noncomputable def CKB (G : Network) (o : Fin G.vertices → ℕ) (v : ℕ) : ℕ :=
  if h : v < G.vertices then (Finset.univ.filter fun u : Fin G.vertices => o u < o ⟨v, h⟩).card
  else 0

theorem CK_B_le (G : Network) (o : Fin G.vertices → ℕ) (v : ℕ) : CKB G o v ≤ G.vertices - 1 := by
  unfold CKB
  split_ifs with h
  · have hs : (Finset.univ.filter fun u : Fin G.vertices => o u < o ⟨v, h⟩) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : (⟨v, h⟩ : Fin G.vertices) ∈ (Finset.univ.filter fun u : Fin G.vertices => o u < o ⟨v, h⟩) := by
        rw [heq]; exact Finset.mem_univ _
      simp at this
    have := Finset.card_lt_card hs
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  · exact Nat.zero_le _

theorem CK_B_edge (G : Network) (o : Fin G.vertices → ℕ) (ho : ∀ e, o (G.tail e) < o (G.head e))
    (e : Fin G.edges) : CKB G o (G.tail e).val + 1 ≤ CKB G o (G.head e).val := by
  unfold CKB
  rw [dif_pos (G.tail e).isLt, dif_pos (G.head e).isLt]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.eta] at hu ⊢
    exact lt_trans hu (ho e)
  · have : G.tail e ∈ (Finset.univ.filter fun u : Fin G.vertices => o u < o ⟨(G.head e).val, (G.head e).isLt⟩) := by
      simp [ho e]
    rw [← heq] at this
    simp at this

theorem CK_iter_length (d : NData) (n : ℕ) :
    ((rankStep d)^[n] (List.replicate (nV d) 0)).length = nV d := by
  cases n with
  | zero => simp
  | succ n => rw [Function.iterate_succ_apply']; exact CK_rankStep_length _ _

theorem CK_iter_bound (G : Network) (o : Fin G.vertices → ℕ) (ho : ∀ e, o (G.tail e) < o (G.head e))
    (n v : ℕ) : ((rankStep (dataOf G))^[n] (List.replicate (nV (dataOf G)) 0)).getD v 0 ≤ CKB G o v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hv : v < nV (dataOf G)
    · rw [CK_rankStep_getD _ _ _ hv]
      apply CK_foldl_max_le _ _ _ (ih v)
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨e, he, rfl⟩ := hx
      split_ifs with hev
      · rw [CK_nE] at he
        have h1 := CK_eT G ⟨e, he⟩
        have h2 := CK_eH G ⟨e, he⟩
        simp only at h1 h2
        rw [h1]
        rw [h2] at hev
        subst hev
        exact le_trans (Nat.add_le_add_right (ih _) 1) (CK_B_edge G o ho ⟨e, he⟩)
      · exact Nat.zero_le _
    · rw [CK_rankStep_getD_out _ _ _ hv]; exact Nat.zero_le _

theorem CK_sum_strict (d : NData) (r : List ℕ) (hr : r.length = nV d) (hne : rankStep d r ≠ r) :
    (∑ v ∈ Finset.range (nV d), r.getD v 0) + 1 ≤
      ∑ v ∈ Finset.range (nV d), (rankStep d r).getD v 0 := by
  have hex : ∃ v < nV d, r.getD v 0 ≠ (rankStep d r).getD v 0 := by
    by_contra hc
    push Not at hc
    apply hne
    apply List.ext_getElem (by rw [CK_rankStep_length, hr])
    intro v h1 h2
    have := hc v (by rw [CK_rankStep_length] at h1; exact h1)
    rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1] at this
    exact this.symm
  obtain ⟨v, hv, hdiff⟩ := hex
  apply Finset.sum_lt_sum (fun u _ => CK_rankStep_ge d r hr u)
  exact ⟨v, Finset.mem_range.2 hv, lt_of_le_of_ne (CK_rankStep_ge d r hr v) hdiff⟩

theorem CK_fixed (G : Network) (o : Fin G.vertices → ℕ) (ho : ∀ e, o (G.tail e) < o (G.head e))
    (hV : 0 < G.vertices) :
    rankStep (dataOf G) (ranks (dataOf G)) = ranks (dataOf G) := by
  set d := dataOf G
  set f := rankStep d
  set r0 := List.replicate (nV d) 0
  have hVd : nV d = G.vertices := rfl
  -- some round below V*V is a fixed point
  have hex : ∃ n < nV d * nV d, f (f^[n] r0) = f^[n] r0 := by
    by_contra hc
    push Not at hc
    have hgrow : ∀ n, n ≤ nV d * nV d → n ≤ ∑ v ∈ Finset.range (nV d), (f^[n] r0).getD v 0 := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := CK_sum_strict d (f^[n] r0) (CK_iter_length d n) (hc n (by omega))
        rw [Function.iterate_succ_apply']
        show n + 1 ≤ ∑ v ∈ Finset.range (nV d), (rankStep d (f^[n] r0)).getD v 0
        omega
    have hbound : ∑ v ∈ Finset.range (nV d), (f^[nV d * nV d] r0).getD v 0 ≤
        ∑ v ∈ Finset.range (nV d), (G.vertices - 1) :=
      Finset.sum_le_sum (fun v _ => le_trans (CK_iter_bound G o ho _ v) (CK_B_le G o v))
    have := hgrow (nV d * nV d) le_rfl
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hbound
    rw [hVd] at this hbound
    have : G.vertices * G.vertices ≤ G.vertices * (G.vertices - 1) := le_trans this hbound
    have h3 : G.vertices * (G.vertices - 1) < G.vertices * G.vertices :=
      Nat.mul_lt_mul_of_pos_left (by omega) hV
    omega
  obtain ⟨n, hn, hfix⟩ := hex
  have hstab : ∀ m, f^[m] (f^[n] r0) = f^[n] r0 := fun m => Function.iterate_fixed hfix m
  have : ranks d = f^[n] r0 := by
    show f^[nV d * nV d] r0 = _
    have : nV d * nV d = (nV d * nV d - n) + n := by omega
    rw [this, Function.iterate_add_apply, hstab]
  rw [this]; exact hfix

theorem solution (G : Network) : dagOK (dataOf G) = true ↔ NetworkDAG G := by
  simp only [dagOK, List.all_eq_true, List.mem_range, decide_eq_true_eq, CK_nE]
  constructor
  · intro h
    refine ⟨fun v => (ranks (dataOf G)).getD v.val 0, fun e => ?_⟩
    have := h e.val e.isLt
    rw [CK_eT, CK_eH] at this
    exact this
  · rintro ⟨o, ho⟩ e he
    have hV : 0 < G.vertices := lt_of_le_of_lt (Nat.zero_le _) (G.tail ⟨e, he⟩).isLt
    have hfix := CK_fixed G o ho hV
    have h1 := CK_rankStep_edge (dataOf G) (ranks (dataOf G)) e (by rw [CK_nE]; exact he)
      (by rw [CK_eH G ⟨e, he⟩]; exact (G.head _).isLt)
    rw [hfix] at h1
    omega
