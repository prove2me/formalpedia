-- Prove2me | solution 1 for ConsiderThenChoose.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:58:49.184632+00:00
-- url     : https://prove2.me/submissions/a369fcc4-7a03-4926-8be1-9d2ad102f14b

import Definitions.hex_62.hex_80.Def_ConsiderThenChoose_stateSpace
import Definitions.hex_9c.hex_4b.Def_ConsiderThenChoose_phi

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 600000

namespace ConsiderThenChoose

private lemma broad_component_covered {N K : ℕ} (C : Fin K → Finset (Fin N))
    (S S' : Finset (Fin N)) (T T' : Finset (Fin K))
    (hc : IsComponent C S T S' T') (hT : T'.Nonempty)
    (p : Fin N) (hp : p ∈ S') : ∃ u ∈ T', p ∈ C u := by
  classical
  obtain ⟨t, ht⟩ := hT
  let vp : vtx S' T' := ⟨Sum.inl p, by simp [vtx, hp]⟩
  let vt : vtx S' T' := ⟨Sum.inr t, by simp [vtx, ht]⟩
  letI : Nontrivial (vtx S' T') := ⟨⟨vp, vt, by
    intro he
    have he' := congrArg Subtype.val he
    simp [vp, vt] at he'⟩⟩
  obtain ⟨v, hv⟩ := hc.2.2.1.preconnected.exists_adj_of_nontrivial vp
  rcases v with ⟨v, hvm⟩
  cases v with
  | inl q => simpa [SimpleGraph.induce_adj, vp, bipGraph, SimpleGraph.fromRel_adj] using hv
  | inr u =>
    refine ⟨u, ?_, ?_⟩
    · simpa [vtx] using hvm
    · simpa [SimpleGraph.induce_adj, vp, bipGraph, SimpleGraph.fromRel_adj] using hv

private lemma broad_component_closed {N K : ℕ} (C : Fin K → Finset (Fin N))
    (S S' : Finset (Fin N)) (T T' : Finset (Fin K))
    (hc : IsComponent C S T S' T')
    (p : Fin N) (hp : p ∈ S) (u : Fin K) (hu : u ∈ T') (hpu : p ∈ C u) :
    p ∈ S' := by
  have h := hc.2.2.2 (Sum.inr u) (by simp [vtx, hu])
    (Sum.inl p) (by simp [vtx, hp]) (by simp [bipGraph, SimpleGraph.fromRel_adj, hpu])
  simpa [vtx] using h

private lemma broad_state_invariant {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x) :
    ∀ p : Fin N, p ∈ x.1 ↔ (∃ q ∈ x.1, q ≤ p) ∧ ∃ u ∈ x.2, p ∈ C u := by
  classical
  induction hx with
  | @root S' T' hc hS hT =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT p hp⟩
    · rintro ⟨_, u, hu, hpu⟩
      exact broad_component_closed C _ _ _ _ hc p (Finset.mem_univ p) u hu hpu
  | @stock S S' T T' hx hS hc hS' hT' ih =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT' p hp⟩
    · rintro ⟨⟨q, hq, hqp⟩, u, hu, hpu⟩
      have hq0 := Finset.mem_erase.mp (hc.1 hq)
      have hu0 := Finset.mem_sdiff.mp (hc.2.1 hu)
      have hpS : p ∈ S := (ih p).mpr ⟨⟨q, hq0.2, hqp⟩, u, hu0.1, hpu⟩
      have hqmin : S.min' hS < q := lt_of_le_of_ne (Finset.min'_le S q hq0.2) hq0.1.symm
      have hpEr : p ∈ S.erase (S.min' hS) :=
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le hqmin hqp), hpS⟩
      exact broad_component_closed C _ _ _ _ hc p hpEr u hu hpu
  | @skip S S' T T' hx hS hc hS' hT' ih =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT' p hp⟩
    · rintro ⟨⟨q, hq, hqp⟩, u, hu, hpu⟩
      have hq0 := Finset.mem_erase.mp (hc.1 hq)
      have hu0 := hc.2.1 hu
      have hpS : p ∈ S := (ih p).mpr ⟨⟨q, hq0.2, hqp⟩, u, hu0, hpu⟩
      have hqmin : S.min' hS < q := lt_of_le_of_ne (Finset.min'_le S q hq0.2) hq0.1.symm
      have hpEr : p ∈ S.erase (S.min' hS) :=
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le hqmin hqp), hpS⟩
      exact broad_component_closed C _ _ _ _ hc p hpEr u hu hpu
end ConsiderThenChoose

namespace ConsiderThenChoose
private lemma broad_state_facts {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x) :
    x.1.Nonempty ∧ x.2.Nonempty ∧ ((bipGraph C).induce (vtx x.1 x.2)).Connected := by
  cases hx with
  | root hc hs ht => exact ⟨hs, ht, hc.2.2.1⟩
  | stock _ _ hc hs ht => exact ⟨hs, ht, hc.2.2.1⟩
  | skip _ _ hc hs ht => exact ⟨hs, ht, hc.2.2.1⟩

private lemma broad_boundary {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x) :
    ∀ p ∈ x.1, ∀ u, p ∈ C u → u ∉ x.2 →
      ∃ r, (∀ q ∈ x.1, r < q) ∧ r ∈ C u ∧ ∀ v ∈ x.2, r ∉ C v := by
  classical
  induction hx with
  | @root S' T' hc hS hT =>
    intro p hp u hpu hu
    have hu' : (Sum.inr u : Fin N ⊕ Fin K) ∈ vtx S' T' :=
      hc.2.2.2 (Sum.inl p) (by simp [vtx, hp]) (Sum.inr u) (by simp [vtx])
        (by simp [bipGraph, hpu])
    exact (hu (by simpa [vtx] using hu')).elim
  | @stock S S' T T' hx hS hc hS' hT' ih =>
    intro p hp u hpu hu
    by_cases huT : u ∈ T
    · by_cases hmu : S.min' hS ∈ C u
      · refine ⟨S.min' hS, ?_, hmu, ?_⟩
        · intro q hq
          have hq0 := Finset.mem_erase.mp (hc.1 hq)
          exact lt_of_le_of_ne (Finset.min'_le S q hq0.2) hq0.1.symm
        · intro v hv
          have hv0 := (Finset.mem_sdiff.mp (hc.2.1 hv)).2
          simpa [typesOf] using hv0
      · have hu' : (Sum.inr u : Fin N ⊕ Fin K) ∈ vtx S' T' :=
          hc.2.2.2 (Sum.inl p) (by simp [vtx, hp]) (Sum.inr u)
            (by simp [vtx, huT, typesOf, hmu]) (by simp [bipGraph, hpu])
        exact (hu (by simpa [vtx] using hu')).elim
    · obtain ⟨r, hrlt, hru, hrn⟩ := ih p (Finset.mem_erase.mp (hc.1 hp)).2 u hpu huT
      exact ⟨r, fun q hq => hrlt q (Finset.mem_erase.mp (hc.1 hq)).2, hru,
        fun v hv => hrn v (Finset.mem_sdiff.mp (hc.2.1 hv)).1⟩
  | @skip S S' T T' hx hS hc hS' hT' ih =>
    intro p hp u hpu hu
    by_cases huT : u ∈ T
    · have hu' : (Sum.inr u : Fin N ⊕ Fin K) ∈ vtx S' T' :=
        hc.2.2.2 (Sum.inl p) (by simp [vtx, hp]) (Sum.inr u)
          (by simp [vtx, huT]) (by simp [bipGraph, hpu])
      exact (hu (by simpa [vtx] using hu')).elim
    · obtain ⟨r, hrlt, hru, hrn⟩ := ih p (Finset.mem_erase.mp (hc.1 hp)).2 u hpu huT
      exact ⟨r, fun q hq => hrlt q (Finset.mem_erase.mp (hc.1 hq)).2, hru,
        fun v hv => hrn v (hc.2.1 hv)⟩

private lemma broad_phi_min {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x)
    (hS : x.1.Nonempty) : x.1.min' hS ∈ phi C x := by
  classical
  have hm := Finset.min'_mem x.1 hS
  have hcover := ((broad_state_invariant C x hx (x.1.min' hS)).mp hm).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (fun q hq => Finset.min'_le _ q hq), hcover⟩

private lemma broad_walk_subset {V : Type} (G : SimpleGraph V) (S T : Set V)
    (hstep : ∀ u ∈ S, u ∈ T → ∀ v ∈ S, G.Adj u v → v ∈ T)
    {u v : S} (w : (G.induce S).Walk u v) (hu : u.val ∈ T) : v.val ∈ T := by
  induction w with
  | nil => exact hu
  | cons ha tail ih => exact ih (hstep _ (Subtype.prop _) hu _ (Subtype.prop _) ha)

private lemma broad_state_subset_of_phi {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x y : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x)
    (hy : InStateSpace C y) (hphi : phi C x = phi C y) :
    vtx x.1 x.2 ⊆ vtx y.1 y.2 := by
  classical
  obtain ⟨hxS, hxT, hxconn⟩ := broad_state_facts C x hx
  obtain ⟨hyS, hyT, hyconn⟩ := broad_state_facts C y hy
  have hxmin := broad_phi_min C x hx hxS
  have hymin := broad_phi_min C y hy hyS
  have hmine : x.1.min' hxS = y.1.min' hyS := by
    apply le_antisymm
    · rw [hphi] at hxmin
      exact (Finset.mem_filter.mp hxmin).2.1 _ (Finset.min'_mem _ _)
    · rw [← hphi] at hymin
      exact (Finset.mem_filter.mp hymin).2.1 _ (Finset.min'_mem _ _)
  let m : vtx x.1 x.2 := ⟨Sum.inl (x.1.min' hxS), by simpa [vtx] using (Finset.min'_mem x.1 hxS)⟩
  have hm : m.val ∈ vtx y.1 y.2 := by
    have hym : x.1.min' hxS ∈ y.1 := by
      rw [hmine]
      exact Finset.min'_mem _ _
    simpa [m, vtx] using hym
  have hstep : ∀ a ∈ vtx x.1 x.2, a ∈ vtx y.1 y.2 →
      ∀ b ∈ vtx x.1 x.2, (bipGraph C).Adj a b → b ∈ vtx y.1 y.2 := by
    intro a hax hay b hbx hab
    cases a with
    | inl p =>
      have hpy : p ∈ y.1 := by simpa [vtx] using hay
      cases b with
      | inl q => simp [bipGraph] at hab
      | inr u =>
        have hux : u ∈ x.2 := by simpa [vtx] using hbx
        have hpu : p ∈ C u := by simpa [bipGraph] using hab
        have huy : u ∈ y.2 := by
          by_contra huy
          obtain ⟨r, hrlt, hru, hrn⟩ := broad_boundary C y hy p hpy u hpu huy
          have hrphi : r ∈ phi C x := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, u, hux, hru⟩
            intro q hq
            have hlt := hrlt _ (Finset.min'_mem y.1 hyS)
            rw [← hmine] at hlt
            exact (le_of_lt hlt).trans (Finset.min'_le x.1 q hq)
          rw [hphi] at hrphi
          obtain ⟨v, hv, hrv⟩ := (Finset.mem_filter.mp hrphi).2.2
          exact hrn v hv hrv
        simpa [vtx] using huy
    | inr u =>
      have huy : u ∈ y.2 := by simpa [vtx] using hay
      cases b with
      | inr v => simp [bipGraph] at hab
      | inl p =>
        have hpx : p ∈ x.1 := by simpa [vtx] using hbx
        have hpu : p ∈ C u := by simpa [bipGraph] using hab
        have hpy : p ∈ y.1 := (broad_state_invariant C y hy p).mpr
          ⟨⟨y.1.min' hyS, Finset.min'_mem _ _,
            hmine ▸ Finset.min'_le x.1 p hpx⟩, u, huy, hpu⟩
        simpa [vtx] using hpy
  intro v hv
  obtain ⟨walk⟩ := hxconn.preconnected m ⟨v, hv⟩
  exact broad_walk_subset _ _ _ hstep walk hm

private lemma broad_phi_inj {N K : ℕ} (C : Fin K → Finset (Fin N)) :
    Set.InjOn (phi C) (stateSpace C) := by
  intro x hx y hy hphi
  have hxy := broad_state_subset_of_phi C x y hx hy hphi
  have hyx := broad_state_subset_of_phi C y x hy hx hphi.symm
  apply Prod.ext <;> apply Finset.ext
  · intro p
    have hh := Set.Subset.antisymm hxy hyx
    have h := Set.ext_iff.mp hh (Sum.inl p)
    simpa [vtx] using h
  · intro u
    have hh := Set.Subset.antisymm hxy hyx
    have h := Set.ext_iff.mp hh (Sum.inr u)
    simpa [vtx] using h
end ConsiderThenChoose

open ConsiderThenChoose

theorem solution {N K : ℕ} (C : Fin K → Finset (Fin N)) :
    Set.InjOn (phi C) (stateSpace C) ∧
      (stateSpace C).ncard = (phi C '' stateSpace C).ncard := by
  have hi := broad_phi_inj C
  exact ⟨hi, (Set.ncard_image_of_injOn hi).symm⟩

