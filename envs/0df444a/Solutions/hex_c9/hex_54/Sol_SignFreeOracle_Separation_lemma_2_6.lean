-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:51.753301+00:00
-- url     : https://prove2.me/submissions/beef44f7-ec99-4fc6-b909-c70ad3b2d96b

import Definitions.hex_77.hex_cf.Def_SignFreeOracle_Separation_Graph

set_option autoImplicit false

namespace SPECA26

open SimpleGraph


theorem jensen_log {ι : Type} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, Real.log (x i) ≤ s.card * (Real.log (∑ i ∈ s, x i) - Real.log s.card) := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw : ∑ i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := s)
    (w := fun _ => 1 / (s.card : ℝ)) (p := x) (fun _ _ => by positivity) hw (fun i hi => hx i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have hS : 0 < ∑ i ∈ s, x i := Finset.sum_pos hx hs
  rw [Real.log_mul (by positivity) (ne_of_gt hS), one_div, Real.log_inv] at h
  have e : ∑ i ∈ s, Real.log (x i) = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (x i)) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith

theorem convex_f : ConvexOn ℝ (Set.Ici (2:ℝ)) (fun x => x * Real.log (x - 1)) := by
  have hderiv : ∀ x : ℝ, 1 < x → HasDerivAt (fun x => x * Real.log (x - 1))
      (1 * Real.log (x - 1) + x * (1 / (x - 1))) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 := h1.log (by linarith)
    exact (hasDerivAt_id x).mul h2
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 2) ?_ ?_ ?_
  · intro x hx
    have hx' : (2:ℝ) ≤ x := hx
    exact ((hderiv x (by linarith)).continuousAt).continuousWithinAt
  · rw [interior_Ici]; intro x hx
    have hx' : (2:ℝ) < x := hx
    exact (hderiv x (by linarith)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx' : (2:ℝ) < x := hx
    have hy' : (2:ℝ) < y := hy
    rw [(hderiv x (by linarith)).deriv, (hderiv y (by linarith)).deriv]
    have hl : 1 - ((y - 1) / (x - 1))⁻¹ ≤ Real.log ((y - 1) / (x - 1)) :=
      Real.one_sub_inv_le_log_of_pos (by apply div_pos <;> linarith)
    rw [inv_div, Real.log_div (by linarith) (by linarith)] at hl
    have hx1 : x - 1 ≠ 0 := by linarith
    have hy1 : y - 1 ≠ 0 := by linarith
    have e1 : x * (1 / (x - 1)) = 1 + 1 / (x - 1) := by field_simp; ring
    have e2 : y * (1 / (y - 1)) = 1 + 1 / (y - 1) := by field_simp; ring
    rw [e1, e2]
    have key : 1 / (x - 1) - 1 / (y - 1) ≤ 1 - (x - 1) / (y - 1) := by
      rw [show 1 / (x - 1) - 1 / (y - 1) = (y - x) / ((x - 1) * (y - 1)) by field_simp; ring,
        show 1 - (x - 1) / (y - 1) = (y - x) / (y - 1) by field_simp; ring]
      apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)
    linarith


section
variable {V : Type} {G : SimpleGraph V}



def NB {a b : V} (p : G.Walk a b) : Prop :=
  ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)

theorem NB_tail {a y b : V} (h : G.Adj a y) (p : G.Walk y b) (hp : NB (Walk.cons h p)) : NB p := by
  intro i hi
  have := hp (i + 1) (by simp; omega)
  simpa [Walk.getVert_cons_succ] using this

theorem edge_not_mem {a y b : V} (h : G.Adj a y) (p : G.Walk y b) (hp : p.IsPath)
    (hnb : NB (Walk.cons h p)) : s(a, y) ∉ p.edges := by
  intro he
  cases p with
  | nil => simp at he
  | @cons _ z _ h2 p'' =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hz : z = a := by
        rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 (G.ne_of_adj h)
        · exact h1.symm
      have := hnb 0 (by simp)
      simp [Walk.getVert_cons_succ, hz] at this
    · exact hp.2 (Walk.snd_mem_support_of_mem_edges p'' he)

theorem isPath_of_NB [DecidableEq V] (L : ℕ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → L < c.length) :
    ∀ {a b : V} (p : G.Walk a b), NB p → p.length ≤ L → p.IsPath := by
  intro a b p
  induction p with
  | nil => intro _ _; exact Walk.IsPath.nil
  | @cons a y b h p ih =>
    intro hnb hlen
    have hp : p.IsPath := ih (NB_tail h p hnb) (by simp at hlen; omega)
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, fun ha => ?_⟩
    have hq : (p.takeUntil a ha).IsPath := hp.takeUntil ha
    have hqlen : (p.takeUntil a ha).length ≤ p.length := Walk.length_takeUntil_le_length p ha
    have hedge : s(a, y) ∉ (p.takeUntil a ha).edges := fun he =>
      edge_not_mem h p hp hnb (Walk.edges_takeUntil_subset_edges p ha he)
    have hc : (Walk.cons h (p.takeUntil a ha)).IsCycle := (Walk.cons_isCycle_iff _ h).2 ⟨hq, hedge⟩
    have := hcyc a _ hc
    simp only [Walk.length_cons] at this hlen
    omega

theorem cycle_of_two_paths [DecidableEq V] {a b : V} (p q : G.Walk a b) (hp : p.IsPath)
    (hq : q.IsPath) (hne : p ≠ q) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length ≤ p.length + q.length := by
  let E : Finset (Sym2 V) := p.edges.toFinset ∪ q.edges.toFinset
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨by simp [E, he], ?_⟩
    exact G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)
  have hqH : ∀ e ∈ q.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨by simp [E, he], ?_⟩
    exact G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)
  have hHG : ∀ e ∈ H.edgeSet, e ∈ G.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    have h1 := he.1
    simp only [E, Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset] at h1
    rcases h1 with h1 | h1
    · exact p.edges_subset_edgeSet h1
    · exact q.edges_subset_edgeSet h1
  have hnotacyc : ¬ H.IsAcyclic := by
    rw [isAcyclic_iff_path_unique]
    intro hu
    have := hu ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
    apply hne
    have h2 := congrArg (fun r : H.Path a b => r.1.support) this
    simp only [Walk.support_transfer] at h2
    exact Walk.ext_support h2
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotacyc
  obtain ⟨v, c, hc⟩ := hnotacyc
  have hcG : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he => hHG e (c.edges_subset_edgeSet he)
  refine ⟨v, c.transfer G hcG, hc.transfer hcG, ?_⟩
  rw [Walk.length_transfer, ← Walk.length_edges]
  have hnd : c.edges.Nodup := hc.edges_nodup
  calc c.edges.length = c.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ E.card := Finset.card_le_card (fun e he => by
        have := c.edges_subset_edgeSet (List.mem_toFinset.1 he)
        rw [SimpleGraph.edgeSet_fromEdgeSet] at this
        exact this.1)
    _ ≤ p.edges.toFinset.card + q.edges.toFinset.card := Finset.card_union_le _ _
    _ ≤ p.edges.length + q.edges.length :=
        add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ = p.length + q.length := by simp [Walk.length_edges]


end

section
variable {V : Type} {G : SimpleGraph V}
variable (G) [DecidableEq V] [DecidableRel G.Adj]

def nbr (S : Finset V) (v : V) : Finset V := S.filter (fun u => G.Adj v u)

omit [DecidableEq V] in
theorem mem_nbr {S : Finset V} {v u : V} : u ∈ nbr G S v ↔ u ∈ S ∧ G.Adj v u := Finset.mem_filter

noncomputable def NN (S : Finset V) : ℕ → V → V → ℝ
  | 0, _, _ => 1
  | k + 1, u, v => ∑ w ∈ (nbr G S v).erase u, NN S k v w

def RR (S : Finset V) : ℕ → V → V → Finset V
  | 0, _, v => {v}
  | k + 1, u, v => ((nbr G S v).erase u).biUnion (RR S k v)

theorem RR_sub (S : Finset V) : ∀ (k : ℕ) (u v : V), v ∈ S → RR G S k u v ⊆ S := by
  intro k
  induction k with
  | zero => intro u v hv; simp [RR, hv]
  | succ k ih =>
    intro u v hv x hx
    simp only [RR, Finset.mem_biUnion] at hx
    obtain ⟨w, hw, hx⟩ := hx
    exact ih v w ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).1 hx

theorem walk_of_mem_RR (S : Finset V) : ∀ (k : ℕ) (u v x : V), G.Adj u v → x ∈ RR G S k u v →
    ∃ p : G.Walk u x, p.length = k + 1 ∧ NB p ∧ p.getVert 1 = v := by
  intro k
  induction k with
  | zero =>
    intro u v x huv hx
    simp only [RR, Finset.mem_singleton] at hx
    subst hx
    refine ⟨Walk.cons huv Walk.nil, by simp, ?_, by simp [Walk.getVert_cons_succ]⟩
    intro i hi; simp at hi
  | succ k ih =>
    intro u v x huv hx
    simp only [RR, Finset.mem_biUnion] at hx
    obtain ⟨w, hw, hx⟩ := hx
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    have hvw : G.Adj v w := ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).2
    obtain ⟨p, hpl, hpnb, hp1⟩ := ih v w x hvw hx
    refine ⟨Walk.cons huv p, by simp [hpl], ?_, by simp [Walk.getVert_cons_succ]⟩
    intro i hi
    cases i with
    | zero =>
      simp only [Walk.getVert_zero, zero_add, Walk.getVert_cons_succ, hp1]
      exact fun h => hwu h.symm
    | succ j =>
      simp only [Walk.getVert_cons_succ, show j + 1 + 2 = (j + 2) + 1 by omega]
      exact hpnb j (by simp at hi; omega)

theorem disjoint_RR (S : Finset V) (L : ℕ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → L < c.length)
    (k : ℕ) (hk : 2 * (k + 1) ≤ L) (v w w' : V) (hw : G.Adj v w) (hw' : G.Adj v w')
    (hne : w ≠ w') : Disjoint (RR G S k v w) (RR G S k v w') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨p, hpl, hpnb, hp1⟩ := walk_of_mem_RR G S k v w x hw hx
  obtain ⟨q, hql, hqnb, hq1⟩ := walk_of_mem_RR G S k v w' x hw' hx'
  have hpp := isPath_of_NB L hcyc p hpnb (by omega)
  have hqp := isPath_of_NB L hcyc q hqnb (by omega)
  have hpq : p ≠ q := by
    rintro rfl; exact hne (hp1.symm.trans hq1)
  obtain ⟨z, c, hc, hcl⟩ := cycle_of_two_paths p q hpp hqp hpq
  have := hcyc z c hc
  omega

theorem card_RR (S : Finset V) (L : ℕ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → L < c.length) :
    ∀ (k : ℕ), 2 * (k + 1) ≤ L → ∀ (u v : V), v ∈ S →
      ((RR G S k u v).card : ℝ) = NN G S k u v := by
  intro k
  induction k with
  | zero => intro _ u v _; simp [RR, NN]
  | succ k ih =>
    intro hk u v hv
    simp only [RR, NN]
    rw [Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl (fun w hw => ?_)
      exact ih (by omega) v w ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).1
    · intro w hw w' hw' hne
      exact disjoint_RR G S L hcyc k (by omega) v w w'
        ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).2
        ((mem_nbr G).1 (Finset.mem_of_mem_erase hw')).2 hne

theorem W_le (S : Finset V) (L : ℕ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → L < c.length)
    (k : ℕ) (hk : 2 * (k + 1) ≤ L) (v : V) :
    ∑ w ∈ nbr G S v, NN G S k v w ≤ S.card := by
  have hdisj : ((nbr G S v : Finset V) : Set V).PairwiseDisjoint (RR G S k v) := by
    intro w hw w' hw' hne
    exact disjoint_RR G S L hcyc k hk v w w' ((mem_nbr G).1 hw).2 ((mem_nbr G).1 hw').2 hne
  have h1 := Finset.card_biUnion hdisj
  have h2 : ((nbr G S v).biUnion (RR G S k v)).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_biUnion] at hx
    obtain ⟨w, hw, hx⟩ := hx
    exact RR_sub G S k v w ((mem_nbr G).1 hw).1 hx
  have h3 : ∑ w ∈ nbr G S v, NN G S k v w = ∑ w ∈ nbr G S v, ((RR G S k v w).card : ℝ) :=
    Finset.sum_congr rfl (fun w hw => (card_RR G S L hcyc k hk v w ((mem_nbr G).1 hw).1).symm)
  rw [h3]
  have : (((nbr G S v).biUnion (RR G S k v)).card : ℝ) = ∑ w ∈ nbr G S v, ((RR G S k v w).card : ℝ) := by
    rw [h1]; push_cast; rfl
  rw [← this]
  exact_mod_cast h2


theorem NN_ge_one (S : Finset V) (hmin : ∀ v ∈ S, 2 ≤ (nbr G S v).card) :
    ∀ (k : ℕ) (u v : V), v ∈ S → 1 ≤ NN G S k u v := by
  intro k
  induction k with
  | zero => intro u v _; simp [NN]
  | succ k ih =>
    intro u v hv
    simp only [NN]
    have hne : ((nbr G S v).erase u).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := nbr G S v) (a := u)
      have := hmin v hv
      omega
    calc (1:ℝ) ≤ ((nbr G S v).erase u).card := by exact_mod_cast hne.card_pos
      _ = ∑ w ∈ (nbr G S v).erase u, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun w hw =>
          ih v w ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).1)

theorem potential (S : Finset V) (hmin : ∀ v ∈ S, 2 ≤ (nbr G S v).card) (k : ℕ) :
    (k:ℝ) * ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) ≤
      ∑ u ∈ S, ∑ v ∈ nbr G S u, Real.log (NN G S k u v) := by
  induction k with
  | zero => simp [NN]
  | succ k ih =>
    have hstep : ∀ u ∈ S, ∀ v ∈ nbr G S u,
        Real.log (((nbr G S v).card : ℝ) - 1) + (1 / (((nbr G S v).card : ℝ) - 1)) *
          ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w)
          ≤ Real.log (NN G S (k + 1) u v) := by
      intro u hu v hv
      obtain ⟨hvS, huv⟩ := (mem_nbr G).1 hv
      have hun : u ∈ nbr G S v := (mem_nbr G).2 ⟨hu, huv.symm⟩
      have h2 := hmin v hvS
      have hC : (((nbr G S v).erase u).card : ℝ) = ((nbr G S v).card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hun, Nat.cast_sub (by omega)]; simp
      have hCpos : ((nbr G S v).erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hun]; omega
      have hJ := jensen_log ((nbr G S v).erase u) hCpos (fun w => NN G S k v w)
        (fun w hw => lt_of_lt_of_le one_pos
          (NN_ge_one G S hmin k v w ((mem_nbr G).1 (Finset.mem_of_mem_erase hw)).1))
      rw [hC] at hJ
      have hc1 : (1:ℝ) ≤ ((nbr G S v).card : ℝ) - 1 := by
        have : (2:ℝ) ≤ (nbr G S v).card := by exact_mod_cast h2
        linarith
      show _ ≤ Real.log (∑ w ∈ (nbr G S v).erase u, NN G S k v w)
      have hcpos : (0:ℝ) < ((nbr G S v).card : ℝ) - 1 := by linarith
      have h3 : (1 / (((nbr G S v).card : ℝ) - 1)) *
          ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w) ≤
          Real.log (∑ w ∈ (nbr G S v).erase u, NN G S k v w) -
            Real.log (((nbr G S v).card : ℝ) - 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hcpos]
        linarith
      linarith
    have hsym : ∀ (u v : V), u ∈ S ∧ v ∈ nbr G S u ↔ u ∈ nbr G S v ∧ v ∈ S := by
      intro u v
      simp only [mem_nbr]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3.symm⟩
    have hperv : ∀ v ∈ S, ∑ u ∈ nbr G S v,
        (Real.log (((nbr G S v).card : ℝ) - 1) + (1 / (((nbr G S v).card : ℝ) - 1)) *
          ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w)) =
        ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) +
          ∑ w ∈ nbr G S v, Real.log (NN G S k v w) := by
      intro v hv
      have h2 := hmin v hv
      have hcpos : (0:ℝ) < ((nbr G S v).card : ℝ) - 1 := by
        have : (2:ℝ) ≤ (nbr G S v).card := by exact_mod_cast h2
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have e : ∑ u ∈ nbr G S v, ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w) =
          ∑ u ∈ nbr G S v, (∑ w ∈ nbr G S v, Real.log (NN G S k v w) - Real.log (NN G S k v u)) :=
        Finset.sum_congr rfl (fun u hu => Finset.sum_erase_eq_sub hu)
      rw [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    calc ((k + 1 : ℕ) : ℝ) * ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1)
        = ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) +
          (k:ℝ) * ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) := by
          push_cast; ring
      _ ≤ ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) +
          ∑ u ∈ S, ∑ v ∈ nbr G S u, Real.log (NN G S k u v) := by linarith
      _ = ∑ v ∈ S, ∑ u ∈ nbr G S v,
          (Real.log (((nbr G S v).card : ℝ) - 1) + (1 / (((nbr G S v).card : ℝ) - 1)) *
            ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w)) := by
          rw [Finset.sum_congr rfl hperv, Finset.sum_add_distrib]
      _ = ∑ u ∈ S, ∑ v ∈ nbr G S u,
          (Real.log (((nbr G S v).card : ℝ) - 1) + (1 / (((nbr G S v).card : ℝ) - 1)) *
            ∑ w ∈ (nbr G S v).erase u, Real.log (NN G S k v w)) :=
          (Finset.sum_comm' hsym).symm
      _ ≤ ∑ u ∈ S, ∑ v ∈ nbr G S u, Real.log (NN G S (k + 1) u v) :=
          Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hstep u hu v hv))

theorem count_bound (S : Finset V) (hS : S.Nonempty) (hmin : ∀ v ∈ S, 2 ≤ (nbr G S v).card)
    (L : ℕ) (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → L < c.length)
    (k : ℕ) (hk : 2 * (k + 1) ≤ L) :
    ((∑ v ∈ S, ((nbr G S v).card : ℝ)) / S.card - 1) ^ (k + 1) ≤ S.card := by
  set n : ℝ := (S.card : ℝ) with hn
  set D : ℝ := ∑ v ∈ S, ((nbr G S v).card : ℝ) with hD
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hS.card_pos
  have hD2 : 2 * n ≤ D := by
    rw [hD, hn]
    calc 2 * (S.card : ℝ) = ∑ v ∈ S, (2:ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => by exact_mod_cast hmin v hv)
  have hD0 : 0 < D := by linarith
  set a : ℝ := D / n with ha
  have ha2 : 2 ≤ a := by rw [ha, le_div_iff₀ hn0]; linarith
  have hDa : D = a * n := by rw [ha]; field_simp
  set T : ℝ := ∑ u ∈ S, ∑ v ∈ nbr G S u, NN G S k u v with hT
  -- upper bound
  have hTup : T ≤ n * n := by
    calc T ≤ ∑ u ∈ S, n := Finset.sum_le_sum (fun u _ => W_le G S L hcyc k hk u)
      _ = n * n := by rw [Finset.sum_const, nsmul_eq_mul]
  -- lower bound via Jensen over directed edges
  let Dset := S.sigma (fun u => nbr G S u)
  have hDcard : (Dset.card : ℝ) = D := by
    rw [hD, Finset.card_sigma]; push_cast; rfl
  have hDne : Dset.Nonempty := by
    rw [← Finset.card_pos]
    have : (0:ℝ) < Dset.card := by rw [hDcard]; exact hD0
    exact_mod_cast this
  have hpos : ∀ e ∈ Dset, 0 < NN G S k e.1 e.2 := by
    intro e he
    rw [Finset.mem_sigma] at he
    exact lt_of_lt_of_le one_pos (NN_ge_one G S hmin k e.1 e.2 ((mem_nbr G).1 he.2).1)
  have hJ := jensen_log Dset hDne (fun e => NN G S k e.1 e.2) hpos
  rw [hDcard, Finset.sum_sigma, Finset.sum_sigma] at hJ
  have hTpos : 0 < T := by
    have h := Finset.sum_pos hpos hDne
    rw [Finset.sum_sigma] at h
    exact h
  have hpot := potential G S hmin k
  -- convexity
  have hconv : D * Real.log (a - 1) ≤
      ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) := by
    have hw : ∑ v ∈ S, (1 / n) = 1 := by rw [Finset.sum_const, nsmul_eq_mul, ← hn, mul_one_div_cancel hn0.ne']
    have h := convex_f.map_sum_le (t := S) (w := fun _ => 1 / n)
      (p := fun v => ((nbr G S v).card : ℝ)) (fun _ _ => le_of_lt (one_div_pos.2 hn0)) hw
      (fun v hv => by
        show (2:ℝ) ≤ _
        exact_mod_cast hmin v hv)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    have e : 1 / n * D = a := by rw [ha]; ring
    rw [← hD, e] at h
    have := mul_le_mul_of_nonneg_left h hn0.le
    rw [hDa]
    have e2 : n * (1 / n * ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1))
        = ∑ v ∈ S, ((nbr G S v).card : ℝ) * Real.log (((nbr G S v).card : ℝ) - 1) := by
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul]
    rw [e2] at this
    linarith
  have hlog1 : (k:ℝ) * Real.log (a - 1) ≤ Real.log T - Real.log D := by
    have h1 : D * ((k:ℝ) * Real.log (a - 1)) ≤ D * (Real.log T - Real.log D) := by
      have hk0 : (0:ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hconv hk0]
    exact le_of_mul_le_mul_left h1 hD0
  have ha1 : 0 < a - 1 := by linarith
  have hlow : D * (a - 1) ^ k ≤ T := by
    rw [← Real.log_le_log_iff (mul_pos hD0 (pow_pos ha1 k)) hTpos,
      Real.log_mul hD0.ne' (pow_pos ha1 k).ne',
      Real.log_pow]
    linarith
  have h3 : a * (a - 1) ^ k ≤ n := by
    have : a * n * (a - 1) ^ k ≤ n * n := by rw [← hDa]; linarith
    nlinarith
  calc (D / n - 1) ^ (k + 1) = (a - 1) * (a - 1) ^ k := by rw [← ha]; ring
    _ ≤ a * (a - 1) ^ k := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ n := h3


theorem sum_deg_erase (S : Finset V) (v : V) (hv : v ∈ S) :
    ∑ w ∈ S, ((nbr G S w).card : ℝ) =
      ∑ w ∈ S.erase v, ((nbr G (S.erase v) w).card : ℝ) + 2 * (nbr G S v).card := by
  have h1 : ∀ w ∈ S.erase v, ((nbr G S w).card : ℝ) =
      (nbr G (S.erase v) w).card + (if G.Adj w v then 1 else 0) := by
    intro w _
    have e : nbr G (S.erase v) w = (nbr G S w).erase v := by
      unfold nbr; rw [Finset.filter_erase]
    rw [e]
    split_ifs with h
    · have hm : v ∈ nbr G S w := (mem_nbr G).2 ⟨hv, h⟩
      rw [Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.2 ⟨v, hm⟩), Nat.cast_one]
      ring
    · have hm : v ∉ nbr G S w := fun hm => h ((mem_nbr G).1 hm).2
      rw [Finset.erase_eq_of_notMem hm]; ring
  have h2 : ((S.erase v).filter (fun w => G.Adj w v)) = nbr G S v := by
    ext w
    simp only [nbr, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(G.ne_of_adj h2).symm, h1⟩, h2.symm⟩
  rw [← Finset.add_sum_erase S _ hv, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_boole, h2]
  ring

theorem prune (d : ℝ) (hd : 2 ≤ d) (S0 : Finset V) (hS0 : S0.Nonempty)
    (h0 : d * S0.card ≤ ∑ v ∈ S0, ((nbr G S0 v).card : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧ d * S.card ≤ ∑ v ∈ S, ((nbr G S v).card : ℝ) ∧
      ∀ v ∈ S, 2 ≤ (nbr G S v).card := by
  classical
  let F := S0.powerset.filter
    (fun S => S.Nonempty ∧ d * S.card ≤ ∑ v ∈ S, ((nbr G S v).card : ℝ))
  have hF : F.Nonempty := ⟨S0, by simp only [F, Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, hS0, h0⟩⟩
  obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F Finset.card hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hSF
  obtain ⟨hSsub, hSne, hSP⟩ := hSF
  refine ⟨S, hSne, hSP, ?_⟩
  intro v hv
  by_contra hlt
  have hle : (nbr G S v).card ≤ 1 := by omega
  have hdeg : ((nbr G S v).card : ℝ) ≤ 1 := by exact_mod_cast hle
  have hid := sum_deg_erase G S v hv
  have hne' : (S.erase v).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have hc : S.card = 1 := by
      have := Finset.card_erase_add_one hv; rw [he] at this; simpa using this.symm
    rw [he, Finset.sum_empty] at hid
    have hS1 : S = {v} := by
      rw [Finset.card_eq_one] at hc
      obtain ⟨a, ha⟩ := hc
      rw [ha] at hv ⊢
      rw [Finset.mem_singleton] at hv
      rw [hv]
    have h00 : (nbr G S v).card = 0 := by
      rw [hS1]; simp [nbr]
    rw [h00] at hid; rw [hc] at hSP; push_cast at hSP hid; linarith
  have hP' : d * (S.erase v).card ≤ ∑ w ∈ S.erase v, ((nbr G (S.erase v) w).card : ℝ) := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.2 hSne)]
    push_cast
    nlinarith
  have hmem : S.erase v ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(Finset.erase_subset v S).trans hSsub, hne', hP'⟩
  have h1 := hmin _ hmem
  have h2 := Finset.card_erase_lt_of_mem hv
  omega

end

end SPECA26

open SignFreeOracle.Separation in
theorem solution {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (g : ℕ) (d : ℝ) (hg : GirthAtLeast G g) (hd : 2 ≤ d)
    (havg : d ≤ avgDegree G) :
    (d - 1) ^ ((g - 1) / 2) ≤ (Fintype.card V : ℝ) := by
  classical
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos ((g - 1) / 2) with h0 | hpos
  · rw [h0, pow_zero]; exact_mod_cast Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, (g - 1) / 2 = k + 1 := ⟨(g - 1) / 2 - 1, by omega⟩
  have hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → g - 1 < c.length := by
    intro v c hc
    have h1 := hg v c hc
    have h2 : g ≤ c.length := by exact_mod_cast h1
    omega
  have hkL : 2 * (k + 1) ≤ g - 1 := by omega
  have h0 : d * (Finset.univ : Finset V).card ≤
      ∑ v ∈ Finset.univ, ((SPECA26.nbr G Finset.univ v).card : ℝ) := by
    unfold avgDegree at havg
    rw [le_div_iff₀ hn] at havg
    rw [Finset.card_univ]
    have e : ∑ v ∈ Finset.univ, ((SPECA26.nbr G Finset.univ v).card : ℝ) =
        ∑ v, (Nat.card {u : V // G.Adj v u} : ℝ) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [e]; linarith
  obtain ⟨S, hSne, hSP, hmin⟩ := SPECA26.prune G d hd Finset.univ Finset.univ_nonempty h0
  have hcb := SPECA26.count_bound G S hSne hmin (g - 1) hcyc k hkL
  have hSn : (0:ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have ha : d ≤ (∑ v ∈ S, ((SPECA26.nbr G S v).card : ℝ)) / S.card := by
    rw [le_div_iff₀ hSn]; linarith
  rw [hk]
  calc (d - 1) ^ (k + 1) ≤ ((∑ v ∈ S, ((SPECA26.nbr G S v).card : ℝ)) / S.card - 1) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ S.card := hcb
    _ ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
