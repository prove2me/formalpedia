-- Prove2me | solution 1 for MatroidSensOracle.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:44:12.44133+00:00
-- url     : https://prove2.me/submissions/1285a577-382d-4fa7-b100-03f13f49528e

import Mathlib
import Definitions.hex_e0.hex_03.Def_MatroidSensOracle_CostMultigraph
import Theorems.hex_11.hex_6c.Thm_DirKECC1549_Main_unit_flow_min_cut
set_option autoImplicit false
open MatroidSensOracle CostMultigraph DirKECC1549.Main Finset
private def net {n} (G : CostMultigraph (Fin n)) (e : Fin G.m) := (G.arcs.tail e,G.arcs.head e)
private def active {m} (h : Fin m → Bool) := univ.filter fun e => h e = true
private lemma out_active {n} (G : CostMultigraph (Fin n)) (h : Fin G.m → Bool) (v : Fin n) : ((active h).filter (fun e => (net G e).1 = v)).card = G.outflow h v := by unfold active outflow; rw [Finset.filter_filter]; rfl
private lemma in_active {n} (G : CostMultigraph (Fin n)) (h : Fin G.m → Bool) (v : Fin n) : ((active h).filter (fun e => (net G e).2 = v)).card = G.inflow h v := by unfold active inflow; rw [Finset.filter_filter]; rfl
private lemma flow_set {n} (G : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) : {k : ℕ | ∃ h, G.IsFlow s t h ∧ G.value s h = k} = {k : ℕ | ∃ F : Finset (Fin G.m), IsUnitFlow (net G) F s t k} := by
  ext k; constructor
  · rintro ⟨h,flow,val⟩; refine ⟨active h,?_⟩
    let b (v : Fin n) : ℤ := G.outflow h v - (G.inflow h v : ℤ)
    have bal : ∑ v, b v = 0 := by
      simp only [b,← out_active,← in_active, Finset.sum_sub_distrib,← Nat.cast_sum]; rw [← card_eq_sum_card_fiberwise (f:=fun e => (net G e).1) (fun _ _ => mem_univ _),← card_eq_sum_card_fiberwise (f:=fun e => (net G e).2) (fun _ _ => mem_univ _)]; simp
    have atS : b s = k := val
    have off (v) (vs : v ≠ s) (vt : v ≠ t) : b v = 0 := by simp [b,flow v vs vt]
    have all (v) : b v = (if v=s then (k:ℤ) else 0) + (if v=t then b t else 0) := by by_cases e : v=s <;> by_cases f : v=t <;> simp_all
    have bal' := Finset.sum_congr (s₁:=univ) rfl (fun v _ => all v); rw [bal] at bal'; simp [Finset.sum_add_distrib] at bal'
    intro v; rw [out_active,in_active]; change b v = _; rw [all]; split_ifs <;> omega
  · rintro ⟨F,flow⟩; let h (e : Fin G.m) := decide (e ∈ F)
    have eq : active h = F := by ext; simp [active,h]
    have b (v) := flow v
    simp only [← eq, out_active,in_active] at b
    refine ⟨h,fun v hs ht => ?_,?_⟩
    · have := b v; simp [hs,ht] at this; omega
    · simpa [value,st] using b s
private lemma minval {n} (G : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) : IsLeast ((G.cutCapacity) '' {A : Finset (Fin n) | s ∈ A ∧ t ∉ A}) (G.maxFlow s t) := by
  obtain ⟨q,g,l⟩ := unit_flow_min_cut (net G) s t st
  have eq : G.maxFlow s t = q := by rw [maxFlow,flow_set G st]; exact g.csSup_eq
  rw [eq]; exact l
private lemma listcap {n} (l : List (Fin n × Fin n × ℤ)) (A : Finset (Fin n)) : (ofList l).cutCapacity A = (l.map (fun e => if e.1 ∈ A ∧ e.2.1 ∉ A then 1 else 0 : _ → ℕ)).sum := by
  rw [cutCapacity,Finset.card_filter]; change (∑ i : Fin l.length, if (l.get i).1 ∈ A ∧ (l.get i).2.1 ∉ A then 1 else 0) = _
  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
private lemma capacity_add {n} (G : CostMultigraph (Fin n)) (w t : Fin n) (A : Finset (Fin n)) (ht : t ∉ A) : (G.addEdges [(w,t,0)]).cutCapacity A = G.cutCapacity A + (if w ∈ A then 1 else 0) := by
  rw [addEdges,listcap]; simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ht,not_false_eq_true,and_true]; congr 1
  rw [CostMultigraph.toList,List.map_ofFn,List.sum_ofFn,cutCapacity,Finset.card_filter]; rfl

theorem solution {n : ℕ} (G : CostMultigraph (Fin n)) (s t : Fin n) (hst : s ≠ t) (A : Finset (Fin n)) (hA : G.IsNearestMinCut s t A) (w : Fin n) : w ∈ A ↔ w ≠ t ∧ (G.addEdges [(w,t,0)]).maxFlow s t = G.maxFlow s t + 1 := by
  let G' := G.addEdges [(w,t,0)]
  have old := minval G hst; have newcut := minval G' hst
  obtain ⟨X,hX,xval⟩ := old.1; obtain ⟨Y,hY,yval⟩ := newcut.1
  obtain ⟨⟨hs,ht,least⟩,nearest⟩ := hA
  have val : G.cutCapacity A = G.maxFlow s t := le_antisymm (xval ▸ least X hX.1 hX.2) (old.2 ⟨A,⟨hs,ht⟩,rfl⟩)
  have bound := newcut.2 (show G'.cutCapacity A ∈ _ from ⟨A,⟨hs,ht⟩,rfl⟩)
  change G'.maxFlow s t ≤ (G.addEdges [(w,t,0)]).cutCapacity A at bound
  rw [capacity_add _ _ _ _ ht,val] at bound
  constructor
  · intro hw; refine ⟨fun e => ht (e ▸ hw),?_⟩; change G'.maxFlow s t = _
    have l := old.2 (show G.cutCapacity Y ∈ _ from ⟨Y,hY,rfl⟩)
    change (G.addEdges [(w,t,0)]).cutCapacity Y = _ at yval; rw [capacity_add _ _ _ _ hY.2] at yval
    by_cases hy : G.cutCapacity Y = G.maxFlow s t
    · have sy : G.IsMinCut s t Y := ⟨hY.1,hY.2,fun B hB hT => hy ▸ old.2 ⟨B,⟨hB,hT⟩,rfl⟩⟩
      simp [nearest Y sy hw,hy] at yval; omega
    · split_ifs at yval <;> simp [hw] at bound <;> omega
  · rintro ⟨_,eq⟩; by_contra hw; simp [hw] at bound; change G'.maxFlow s t = _ at eq; omega
