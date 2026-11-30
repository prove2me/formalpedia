-- Prove2me | solution 1 for PaperI.Split.ofEquiv.edgeMap_surj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:48:51.498227+00:00
-- url     : https://prove2.me/submissions/e7ade50d-b8d5-4fc0-884c-965e5722173f

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [DecidableEq V]
include hind
namespace PaperI.Split.ofEquiv
theorem _root_.solution {e : Sym2 V} (he : e ∈ G.edgeFinset) : ∃ e₀, edgeMap G E e₀ = e := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
  obtain ⟨sa, rfl⟩ := E.surjective a
  obtain ⟨sb, rfl⟩ := E.surjective b
  rcases sa with i | v <;> rcases sb with j | w
  · have hij : i ≠ j := fun h => hab.ne (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨Sum.inl ⟨(i, j), h⟩, rfl⟩
    · exact ⟨Sum.inl ⟨(j, i), h⟩, Sym2.eq_swap⟩
  · exact ⟨Sum.inr ⟨(w, i), mem_filter.mpr ⟨mem_univ _, hab.symm⟩⟩, Sym2.eq_swap⟩
  · exact ⟨Sum.inr ⟨(v, j), mem_filter.mpr ⟨mem_univ _, hab⟩⟩, rfl⟩
  · exact absurd hab (hind v w)
end PaperI.Split.ofEquiv
