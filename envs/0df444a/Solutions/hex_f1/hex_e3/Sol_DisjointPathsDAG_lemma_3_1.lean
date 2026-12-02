-- Prove2me | solution 1 for DisjointPathsDAG.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:56:35.295163+00:00
-- url     : https://prove2.me/submissions/fea8d909-9725-4aca-a12a-9bd9988ea141

import Mathlib
import Definitions.hex_e9.hex_3a.Def_DisjointPathsDAG_Regional

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DisjointPathsDAG.Dev.L31

open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V] {M k : ℕ}

section walk

variable {α β : Type} {tl hd : α → β} {ok : α → Prop}

lemma walk_mem_verts : ∀ (p : List α) (x y : β), IsWalkOf tl hd ok x y p →
    ∀ d ∈ p, tl d ∈ walkVerts hd x p ∧ hd d ∈ walkVerts hd x p
  | [], _, _, _, d, hd' => by simp at hd'
  | c :: q, x, y, h, d, hd' => by
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.1 hd' with rfl | hq
    · subst h2; simp [walkVerts]
    · obtain ⟨u, v⟩ := walk_mem_verts q (hd c) y h3 d hq
      simp only [walkVerts, List.map_cons, List.mem_cons] at u v ⊢
      tauto

lemma walk_ok : ∀ (p : List α) (x y : β), IsWalkOf tl hd ok x y p → ∀ d ∈ p, ok d
  | [], _, _, _, d, hd' => by simp at hd'
  | c :: q, x, y, h, d, hd' => by
    obtain ⟨h1, _, h3⟩ := h
    rcases List.mem_cons.1 hd' with rfl | hq
    · exact h1
    · exact walk_ok q _ y h3 d hq

end walk

lemma arc_ends (ends : Fin M → V × V) (c d : Fin M × Bool) (h : c.1 = d.1) :
    (arcTail ends c = arcTail ends d ∧ arcHead ends c = arcHead ends d) ∨
    (arcTail ends c = arcHead ends d ∧ arcHead ends c = arcTail ends d) := by
  obtain ⟨e, b⟩ := c
  obtain ⟨e', b'⟩ := d
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [arcTail, arcHead]

lemma incident_not_later (ends : Fin M → V × V) {ok : Fin M × Bool → Prop} (c : Fin M × Bool)
    (q : List (Fin M × Bool)) (a b : V)
    (hw : IsWalkOf (arcTail ends) (arcHead ends) ok a b (c :: q))
    (hn : (walkVerts (arcHead ends) a (c :: q)).Nodup) (d : Fin M × Bool) (hd : d ∈ q) :
    arcTail ends d ≠ a ∧ arcHead ends d ≠ a := by
  obtain ⟨_, _, h3⟩ := hw
  obtain ⟨u, v⟩ := walk_mem_verts q _ b h3 d hd
  have : a ∉ walkVerts (arcHead ends) (arcHead ends c) q := by
    have := hn
    simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
    exact this.1
  constructor
  · rintro rfl; exact this u
  · rintro rfl; exact this v

lemma edge_not_later (ends : Fin M → V × V) {ok : Fin M × Bool → Prop} (c : Fin M × Bool)
    (q : List (Fin M × Bool)) (a b : V)
    (hw : IsWalkOf (arcTail ends) (arcHead ends) ok a b (c :: q))
    (hn : (walkVerts (arcHead ends) a (c :: q)).Nodup) (d : Fin M × Bool) (hd : d ∈ q) :
    d.1 ≠ c.1 := by
  intro h
  have := incident_not_later ends c q a b hw hn d hd
  have hc : arcTail ends c = a := hw.2.1
  rcases arc_ends ends c d h.symm with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact this.1 (h1 ▸ hc)
  · exact this.2 (h1 ▸ hc)

lemma nodup_edges (ends : Fin M → V × V) {ok : Fin M × Bool → Prop} :
    ∀ (p : List (Fin M × Bool)) (a b : V),
    IsWalkOf (arcTail ends) (arcHead ends) ok a b p →
    (walkVerts (arcHead ends) a p).Nodup → (p.map Prod.fst).Nodup
  | [], _, _, _, _ => by simp
  | c :: q, a, b, hw, hn => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨d, hd, hdc⟩ := List.mem_map.1 hm
      exact edge_not_later ends c q a b hw hn d hd hdc.symm.symm
    · refine nodup_edges ends q (arcHead ends c) b hw.2.2 ?_
      have := hn
      simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
      exact this.2

lemma path_ext (ends : Fin M → V × V) {ok ok' : Fin M × Bool → Prop} :
    ∀ (p p' : List (Fin M × Bool)) (a b b' : V),
    IsWalkOf (arcTail ends) (arcHead ends) ok a b p →
    (walkVerts (arcHead ends) a p).Nodup →
    IsWalkOf (arcTail ends) (arcHead ends) ok' a b' p' →
    (walkVerts (arcHead ends) a p').Nodup →
    (∀ e ∈ p.map Prod.fst, e ∈ p'.map Prod.fst) →
    (∀ e ∈ p'.map Prod.fst, e ∈ p.map Prod.fst) → p = p'
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], c' :: q', _, _, _, _, _, _, _, _, h2 => by
    have := h2 c'.1 (by simp)
    simp at this
  | c :: q, [], _, _, _, _, _, _, _, h1, _ => by
    have := h1 c.1 (by simp)
    simp at this
  | c :: q, c' :: q', a, b, b', hw, hn, hw', hn', h1, h2 => by
    have hc1 : c.1 = c'.1 := by
      have := h1 c.1 (by simp)
      rcases List.mem_cons.1 this with h | h
      · exact h
      · exfalso
        obtain ⟨d, hd, hdc⟩ := List.mem_map.1 h
        have hi := incident_not_later ends c' q' a b' hw' hn' d hd
        have hct : arcTail ends c = a := hw.2.1
        rcases arc_ends ends c d hdc.symm with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact hi.1 (h3 ▸ hct)
        · exact hi.2 (h3 ▸ hct)
    have hct : arcTail ends c = a := hw.2.1
    have hct' : arcTail ends c' = a := hw'.2.1
    have hne : arcHead ends c ≠ a := by
      have := hn
      simp only [walkVerts, List.map_cons, List.nodup_cons, List.mem_cons] at this
      intro h
      exact this.1 (Or.inl h.symm)
    have hcc : c = c' := by
      obtain ⟨e, b1⟩ := c
      obtain ⟨e', b2⟩ := c'
      simp only at hc1
      subst hc1
      cases b1 <;> cases b2 <;> simp_all [arcTail, arcHead]
    subst hcc
    congr 1
    refine path_ext ends q q' (arcHead ends c) b b' hw.2.2 ?_ hw'.2.2 ?_ ?_ ?_
    · have := hn
      simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
      exact this.2
    · have := hn'
      simp only [walkVerts, List.map_cons, List.nodup_cons] at this ⊢
      exact this.2
    · intro e he
      have := h1 e (List.mem_cons_of_mem _ he)
      rcases List.mem_cons.1 this with h | h
      · exfalso
        obtain ⟨d, hd, hdc⟩ := List.mem_map.1 he
        exact edge_not_later ends c q a b hw hn d hd (hdc.trans h)
      · exact h
    · intro e he
      have := h2 e (List.mem_cons_of_mem _ he)
      rcases List.mem_cons.1 this with h | h
      · exfalso
        obtain ⟨d, hd, hdc⟩ := List.mem_map.1 he
        exact edge_not_later ends c q' a b' hw' hn' d hd (hdc.trans h)
      · exact h

/-! ### Solutions -/

section sol

variable {ends : Fin M → V × V} {H : Fin k → Set (Fin M × Bool)} {ρ : RegInst V k}

lemma list_single_apply (l : List (Fin M × Bool)) (e : Fin M) :
    ((l.map fun c => Finsupp.single c.1 1).sum : Fin M →₀ ℕ) e = (l.map Prod.fst).count e := by
  induction l with
  | nil => simp
  | cons c q ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
      Finsupp.single_apply]
    by_cases h : c.1 = e <;> simp [h, add_comm]

lemma solExp_apply (P : ρ.I → List (Fin M × Bool)) (e : Fin M) :
    solExp ρ P e = ∑ i, ((P i).map Prod.fst).count e := by
  unfold solExp
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => list_single_apply _ _

lemma list_sum_degree (l : List (Fin M × Bool)) :
    ((l.map fun c => Finsupp.single c.1 1).sum : Fin M →₀ ℕ).sum (fun _ d => d) = l.length := by
  induction l with
  | nil => simp
  | cons c q ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
      Finsupp.sum_single_index (rfl)]
    omega

lemma solExp_degree (P : ρ.I → List (Fin M × Bool)) :
    (solExp ρ P).sum (fun _ d => d) = ∑ i, (P i).length := by
  unfold solExp
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Finset.sum_congr rfl fun i _ => list_sum_degree _

lemma mon_list {F : Type} [CommRing F] (l : List (Fin M × Bool)) :
    ((l.map fun c => (X c.1 : MvPolynomial (Fin M) F)).prod) =
      monomial ((l.map fun c => Finsupp.single c.1 1).sum) 1 := by
  induction l with
  | nil => simp
  | cons c q ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    rw [show (X c.1 : MvPolynomial (Fin M) F) = monomial (Finsupp.single c.1 1) 1 from rfl,
      monomial_mul]; simp

lemma prod_monomial {F : Type} [CommRing F] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → (Fin M →₀ ℕ)) :
    ∏ i ∈ s, (monomial (f i) 1 : MvPolynomial (Fin M) F) = monomial (∑ i ∈ s, f i) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul]; simp

lemma regionalPoly_eq {F : Type} [CommRing F] :
    regionalPoly F ends H ρ = ∑ P ∈ ρ.sols ends H, monomial (solExp ρ P) (1 : F) := by
  unfold regionalPoly solExp
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [mon_list]
  rw [prod_monomial]

lemma mem_listsUpTo' {α : Type} [Fintype α] (l : List α) (L : ℕ) (h : l.length ≤ L) :
    l ∈ listsUpTo α L := by
  classical
  simp only [listsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨l.length, Nat.lt_succ_of_le h, ⟨l, rfl⟩, rfl⟩

lemma path_len {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i : ρ.I) :
    (P i).length + 1 ≤ Fintype.card V := by
  have h := (hS.1 i).2
  have := h.length_le_card
  simpa [walkVerts] using this

lemma mem_sols {P : ρ.I → List (Fin M × Bool)} :
    P ∈ ρ.sols ends H ↔ ρ.IsSol ends H P := by
  classical
  constructor
  · intro h
    simp only [RegInst.sols, Finset.mem_filter] at h
    exact h.2
  · intro hS
    simp only [RegInst.sols, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => mem_listsUpTo' _ _ (by have := path_len hS i; omega), hS⟩

lemma eq_of_shared_vertex {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i j : ρ.I)
    (v : V) (hi : v ∈ walkVerts (arcHead ends) (ρ.a i) (P i))
    (hj : v ∈ walkVerts (arcHead ends) (ρ.a j) (P j)) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.1 (hS.2 i j hne) (List.mem_toFinset.2 hi) (List.mem_toFinset.2 hj)

lemma eq_of_shared_edge {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (i j : ρ.I)
    (d d' : Fin M × Bool) (hd : d ∈ P i) (hd' : d' ∈ P j) (h : d.1 = d'.1) : i = j := by
  obtain ⟨u, _⟩ := walk_mem_verts _ _ _ (hS.1 i).1 d hd
  obtain ⟨u', v'⟩ := walk_mem_verts _ _ _ (hS.1 j).1 d' hd'
  rcases arc_ends ends d d' h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact eq_of_shared_vertex hS i j _ u (h1 ▸ u')
  · exact eq_of_shared_vertex hS i j _ u (h1 ▸ v')

lemma edges_subset {P P' : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hS' : ρ.IsSol ends H P') (hexp : solExp ρ P = solExp ρ P') (i : ρ.I) :
    ∀ d ∈ P i, d.1 ∈ (P' i).map Prod.fst := by
  have key : ∀ (q : List (Fin M × Bool)) (x y : V)
      (ok : Fin M × Bool → Prop), IsWalkOf (arcTail ends) (arcHead ends) ok x y q →
      (∀ d ∈ q, d ∈ P i) → x ∈ walkVerts (arcHead ends) (ρ.a i) (P' i) →
      ∀ d ∈ q, d.1 ∈ (P' i).map Prod.fst := by
    intro q
    induction q with
    | nil => intro _ _ _ _ _ _ d hd; simp at hd
    | cons c q ih =>
      intro x y ok hw hsub hx
      obtain ⟨hok, htl, hw2⟩ := hw
      have hcP : c ∈ P i := hsub c (by simp)
      -- c.1 occurs in some path of P'
      have hpos : ∃ j, c.1 ∈ (P' j).map Prod.fst := by
        by_contra hcon
        push Not at hcon
        have h0 : solExp ρ P' c.1 = 0 := by
          rw [solExp_apply]
          exact Finset.sum_eq_zero fun j _ => List.count_eq_zero.2 (hcon j)
        have h1 : 0 < solExp ρ P c.1 := by
          rw [solExp_apply]
          refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => ((P j).map Prod.fst).count c.1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          exact List.count_pos_iff.2 (List.mem_map_of_mem hcP)
        rw [hexp] at h1
        omega
      obtain ⟨j, hj⟩ := hpos
      obtain ⟨d, hd, hdc⟩ := List.mem_map.1 hj
      obtain ⟨u, v⟩ := walk_mem_verts _ _ _ (hS'.1 j).1 d hd
      have hji : i = j := by
        refine eq_of_shared_vertex hS' i j x hx ?_
        rcases arc_ends ends c d hdc.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact htl ▸ h1 ▸ u
        · exact htl ▸ h1 ▸ v
      subst hji
      have hx2 : arcHead ends c ∈ walkVerts (arcHead ends) (ρ.a i) (P' i) := by
        rcases arc_ends ends c d hdc.symm with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact h1 ▸ v
        · exact h1 ▸ u
      intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hq
      · exact hj
      · exact ih _ y ok hw2 (fun e he => hsub e (List.mem_cons_of_mem _ he)) hx2 d' hq
  intro d hd
  exact key (P i) (ρ.a i) (ρ.b i) _ (hS.1 i).1 (fun _ h => h) (by simp [walkVerts]) d hd

lemma sol_inj {P P' : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P)
    (hS' : ρ.IsSol ends H P') (hexp : solExp ρ P = solExp ρ P') : P = P' := by
  funext i
  refine path_ext ends (P i) (P' i) (ρ.a i) (ρ.b i) (ρ.b i) (hS.1 i).1 (hS.1 i).2
    (hS'.1 i).1 (hS'.1 i).2 ?_ ?_
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact edges_subset hS hS' hexp i d hd
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact edges_subset hS' hS hexp.symm i d hd

lemma sol_squarefree {P : ρ.I → List (Fin M × Bool)} (hS : ρ.IsSol ends H P) (e : Fin M) :
    solExp ρ P e ≤ 1 := by
  rw [solExp_apply]
  by_cases hex : ∃ i, e ∈ (P i).map Prod.fst
  · obtain ⟨i0, hi0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · exact List.nodup_iff_count_le_one.1 (nodup_edges ends _ _ _ (hS.1 i0).1 (hS.1 i0).2) e
    · intro j _ hj
      refine List.count_eq_zero.2 fun hjm => hj ?_
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 hjm
      obtain ⟨d', hd', hde'⟩ := List.mem_map.1 hi0
      exact eq_of_shared_edge hS j i0 d d' hd hd' (hde.trans hde'.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ => List.count_eq_zero.2 (hex j)]
    omega

lemma sol_vertsSubset {P : ρ.I → List (Fin M × Bool)} (hρ : ρ.WF) (hS : ρ.IsSol ends H P)
    (i : ρ.I) : (walkVerts (arcHead ends) (ρ.a i) (P i)).toFinset ⊆ ρ.R := by
  intro v hv
  rw [List.mem_toFinset] at hv
  simp only [walkVerts, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨c, hc, rfl⟩
  · exact (hρ i i.2).1
  · exact (walk_ok _ _ _ (hS.1 i).1 c hc).2.2

lemma sol_degree {P : ρ.I → List (Fin M × Bool)} (hρ : ρ.WF) (hS : ρ.IsSol ends H P) :
    (solExp ρ P).sum (fun _ d => d) ≤ ρ.R.card - 1 := by
  rw [solExp_degree]
  by_cases hne : Nonempty ρ.I
  · have h1 : ∑ i : ρ.I, ((walkVerts (arcHead ends) (ρ.a i) (P i)).toFinset.card) ≤ ρ.R.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hS.2 i j hij)]
      exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => sol_vertsSubset hρ hS i)
    have h2 : ∀ i : ρ.I, (walkVerts (arcHead ends) (ρ.a i) (P i)).toFinset.card = (P i).length + 1 := by
      intro i
      rw [List.toFinset_card_of_nodup (hS.1 i).2]
      simp [walkVerts]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at h1
    have : 0 < Fintype.card ρ.I := Fintype.card_pos
    omega
  · have : IsEmpty ρ.I := not_nonempty_iff.1 hne
    simp

lemma sol_coeff {P : ρ.I → List (Fin M × Bool)} {F : Type} [CommRing F] [Nontrivial F]
    (hS : ρ.IsSol ends H P) : (regionalPoly F ends H ρ).coeff (solExp ρ P) = 1 := by
  classical
  rw [regionalPoly_eq, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single P]
  · simp
  · intro P' hP' hne
    have hS' := mem_sols.1 hP'
    rw [if_neg]
    intro h
    exact hne (sol_inj hS' hS h)
  · intro h; exact absurd (mem_sols.2 hS) h

lemma poly_ne_zero_iff {F : Type} [Field F] :
    regionalPoly F ends H ρ ≠ 0 ↔ ∃ P, ρ.IsSol ends H P := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    rw [regionalPoly_eq]
    exact Finset.sum_eq_zero fun P hP => absurd (mem_sols.1 hP) (hcon P)
  · rintro ⟨P, hS⟩ h
    have := sol_coeff (F := F) hS
    rw [h] at this
    simp at this

lemma poly_totalDegree {F : Type} [Field F] (hρ : ρ.WF) :
    (regionalPoly F ends H ρ).totalDegree ≤ ρ.R.card := by
  rw [regionalPoly_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun P hP => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have := sol_degree hρ (mem_sols.1 hP)
  have h2 : ((solExp ρ P).sum fun _ => id) = (solExp ρ P).sum (fun _ d => d) := rfl
  omega

end sol

lemma sz_fraction {M : ℕ} (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MvPolynomial (Fin M) F) (hp : p ≠ 0) (d : ℕ) (hd : p.totalDegree ≤ d) :
    1 - (d : ℝ) / Fintype.card F ≤
      ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p ≠ 0).card : ℝ) /
        Fintype.card (Fin M → F) := by
  classical
  have hsz := schwartz_zippel_totalDegree hp (Finset.univ : Finset F)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Fin M → F) = Fintype.card F ^ M := by simp
  have hsplit : (Finset.univ.filter fun ξ : Fin M → F => eval ξ p = 0).card +
      (Finset.univ.filter fun ξ : Fin M → F => eval ξ p ≠ 0).card = Fintype.card (Fin M → F) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _ |>.trans rfl
  have hsz' : ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ M ≤ (p.totalDegree : ℝ) / Fintype.card F := by
    have := (NNRat.cast_le (K := ℝ)).2 hsz
    simpa [Fintype.piFinset_univ] using this
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ M := pow_pos hF M
  have hsplit' : ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p ≠ 0).card : ℝ) /
      Fintype.card (Fin M → F) = 1 - ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ M := by
    rw [hcard]
    have : ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p ≠ 0).card : ℝ) =
        (Fintype.card F : ℝ) ^ M - (Finset.univ.filter fun ξ : Fin M → F => eval ξ p = 0).card := by
      rw [hcard] at hsplit
      have : ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p = 0).card : ℝ) +
        ((Finset.univ.filter fun ξ : Fin M → F => eval ξ p ≠ 0).card : ℝ) = (Fintype.card F : ℝ) ^ M := by
        exact_mod_cast hsplit
      linarith
    rw [this]
    push_cast
    rw [sub_div, div_self hpos.ne']
  rw [hsplit']
  have : (p.totalDegree : ℝ) ≤ d := by exact_mod_cast hd
  have : (p.totalDegree : ℝ) / Fintype.card F ≤ d / Fintype.card F := by gcongr
  linarith

end DisjointPathsDAG.Dev.L31

namespace DisjointPathsDAG

open MvPolynomial

theorem chk_lemma_3_1 {V : Type} [Fintype V] [DecidableEq V] {M k : ℕ} (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (ends : Fin M → V × V) (H : Fin k → Set (Fin M × Bool)) (ρ : RegInst V k)
    (hρ : ρ.WF) :
    (∀ P P' : ρ.I → List (Fin M × Bool), ρ.IsSol ends H P → ρ.IsSol ends H P' → P ≠ P' →
      solExp ρ P ≠ solExp ρ P') ∧
    (∀ P : ρ.I → List (Fin M × Bool), ρ.IsSol ends H P →
      (∀ e, solExp ρ P e ≤ 1) ∧ (solExp ρ P).sum (fun _ d => d) ≤ ρ.R.card - 1 ∧
      (regionalPoly F ends H ρ).coeff (solExp ρ P) = 1) ∧
    (regionalPoly F ends H ρ ≠ 0 ↔ ∃ P, ρ.IsSol ends H P) ∧
    ((∃ P, ρ.IsSol ends H P) →
      1 - (ρ.R.card : ℝ) / Fintype.card F ≤
        ((Finset.univ.filter fun ξ : Fin M → F => eval ξ (regionalPoly F ends H ρ) ≠ 0).card : ℝ) /
          Fintype.card (Fin M → F)) := by
  refine ⟨fun P P' hS hS' hne h => hne (Dev.L31.sol_inj hS hS' h), fun P hS => ⟨Dev.L31.sol_squarefree hS, Dev.L31.sol_degree hρ hS, Dev.L31.sol_coeff hS⟩, Dev.L31.poly_ne_zero_iff, fun h => ?_⟩
  exact Dev.L31.sz_fraction F _ (Dev.L31.poly_ne_zero_iff.2 h) _ (Dev.L31.poly_totalDegree hρ)

end DisjointPathsDAG
end

theorem solution : type_of% @DisjointPathsDAG.chk_lemma_3_1 := @DisjointPathsDAG.chk_lemma_3_1
