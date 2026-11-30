-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_matching_number
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:05.614129+00:00
-- url     : https://prove2.me/submissions/e32b12f8-3747-405e-a845-a0fb28fa1599

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_matching

open FluidGreedyMatching.CliqueBomb

section generic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- endpoint selector of an unordered pair -/
noncomputable def endp (p : Sym2 V × Bool) : V :=
  if p.2 then (Quot.out p.1).1 else (Quot.out p.1).2

theorem mk_out (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := by
  exact Quot.out_eq e

theorem out_fst_mem (e : Sym2 V) : (Quot.out e).1 ∈ e := by
  have h := mk_out e
  have : (Quot.out e).1 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_left _ _
  rwa [h] at this

theorem out_snd_mem (e : Sym2 V) : (Quot.out e).2 ∈ e := by
  have h := mk_out e
  have : (Quot.out e).2 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_right _ _
  rwa [h] at this

theorem endp_mem (p : Sym2 V × Bool) : endp p ∈ p.1 := by
  unfold endp
  split_ifs
  · exact out_fst_mem _
  · exact out_snd_mem _

theorem edge_unique {M : G.Subgraph} (hM : M.IsMatching) {v : V} {e e' : Sym2 V}
    (he : e ∈ M.edgeSet) (he' : e' ∈ M.edgeSet) (hv : v ∈ e) (hv' : v ∈ e') : e = e' := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hv'
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he he'
  rw [hM.eq_of_adj_left he he']

theorem endp_injOn {M : G.Subgraph} (hM : M.IsMatching) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ M.edgeSet) :
    Set.InjOn endp ((E ×ˢ (Finset.univ : Finset Bool) : Finset (Sym2 V × Bool)) : Set (Sym2 V × Bool)) := by
  rintro ⟨e, b⟩ hp ⟨e', b'⟩ hp' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
    Set.mem_univ, and_true, Finset.mem_product, Finset.mem_univ] at hp hp'
  have h1 := endp_mem (e, b)
  have h2 := endp_mem (e', b')
  rw [heq] at h1
  have hee : e = e' := edge_unique hM (hE e hp) (hE e' hp') h1 h2
  subst hee
  refine Prod.ext rfl ?_
  simp only
  -- distinct endpoints
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset (hE e hp))
  have hne : (Quot.out e).1 ≠ (Quot.out e).2 := by
    intro h; apply hnd; rw [← mk_out e, h]; exact Sym2.mk_isDiag_iff.mpr rfl
  unfold endp at heq
  cases b <;> cases b' <;> simp_all

theorem two_mul_ncard_le {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ Fintype.card V := by
  classical
  set E := (Set.toFinite M.edgeSet).toFinset with hEdef
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => by simpa [hEdef] using he
  have hc : M.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card _ _
  have hinj := endp_injOn hM E hE
  have := Finset.card_le_card_of_injOn endp (s := E ×ˢ (Finset.univ : Finset Bool))
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_univ] at this
  omega

theorem two_mul_ncard_eq {M : G.Subgraph} (hM : M.IsMatching) (hs : ∀ v, v ∈ M.verts) :
    2 * M.edgeSet.ncard = Fintype.card V := by
  classical
  refine le_antisymm (two_mul_ncard_le hM) ?_
  set E := (Set.toFinite M.edgeSet).toFinset with hEdef
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => by simpa [hEdef] using he
  have hc : M.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card _ _
  have hinj := endp_injOn hM E hE
  have himg : (E ×ˢ (Finset.univ : Finset Bool)).image endp = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨w, hw, -⟩ := hM (hs v)
    have hmem : s(v, w) ∈ E := by simpa [hEdef] using hw
    have hv : v ∈ s(v, w) := Sym2.mem_mk_left _ _
    rw [← mk_out (s(v, w))] at hv
    rw [Finset.mem_image]
    rcases Sym2.mem_iff.mp hv with h | h
    · exact ⟨(s(v, w), true), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩,
        by unfold endp; simp only [ite_true]; exact h.symm⟩
    · exact ⟨(s(v, w), false), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩,
        by unfold endp; simp only [Bool.false_eq_true, ite_false]; exact h.symm⟩
  have := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_product] at this
  simp only [Finset.card_univ, Fintype.card_bool] at this
  omega

end generic

section bomb
variable {n m : ℕ}

def pr : BombVertex n m → BombVertex n m
  | .inl (c, i) =>
      if c = 0 then .inl (2, i) else if c = 1 then .inl (3, i)
      else if c = 2 then .inl (0, i) else .inl (1, i)
  | .inr (c, j) => if c = 0 then .inr (1, j) else .inr (0, j)

theorem pr_pr (v : BombVertex n m) : pr (pr v) = v := by
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr]
  · fin_cases c <;> simp [pr]

theorem pr_ne (v : BombVertex n m) : pr v ≠ v := by
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr]
  · fin_cases c <;> simp [pr]

theorem adj_pr (σ : ℝ) (κ : Bool) (v : BombVertex n (satellites σ n)) :
    (doubleBomb σ κ n).Adj v (pr v) := by
  refine ⟨(pr_ne v).symm, ?_⟩
  rcases v with ⟨c, i⟩ | ⟨c, j⟩
  · fin_cases c <;> simp [pr, bombEdge]
  · fin_cases c <;> simp [pr, bombEdge]

def prGraph : SimpleGraph (BombVertex n m) where
  Adj v w := w = pr v
  symm := ⟨fun v w h => by
    show v = pr w
    have h' : w = pr v := h
    rw [h', pr_pr]⟩
  loopless := ⟨fun v h => pr_ne v h.symm⟩

end bomb
end FLHelp_matching

open FluidGreedyMatching.CliqueBomb FLHelp_matching

theorem solution (σ : ℝ) (κ : Bool) (n : ℕ) :
    matchingNumber (doubleBomb σ κ n) = 2 * n + satellites σ n := by
  classical
  have hcard : Fintype.card (BombVertex n (satellites σ n)) = 4 * n + 2 * satellites σ n := by
    simp only [BombVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hle : (prGraph : SimpleGraph (BombVertex n (satellites σ n))) ≤ doubleBomb σ κ n := by
    intro v w h
    have h' : w = pr v := h
    subst h'
    exact adj_pr σ κ v
  set M := SimpleGraph.toSubgraph _ hle with hMdef
  have hMm : M.IsMatching := by
    intro v _
    refine ⟨pr v, rfl, fun w hw => hw⟩
  have hMs : ∀ v, v ∈ M.verts := fun v => Set.mem_univ v
  have hMe := two_mul_ncard_eq hMm hMs
  unfold matchingNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro M' hM'
    have := two_mul_ncard_le (Finset.mem_filter.mp hM').2
    omega
  · have h1 : M ∈ Finset.univ.filter (fun M : (doubleBomb σ κ n).Subgraph => M.IsMatching) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMm⟩
    have := Finset.le_sup (f := fun M : (doubleBomb σ κ n).Subgraph => M.edgeSet.ncard) h1
    omega
