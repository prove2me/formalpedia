-- Prove2me | solution 1 for SquareMaximality.Dual.rectanglePrimal_toSimpleGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:59.314914+00:00
-- url     : https://prove2.me/submissions/53bfdc8f-c0fb-4e80-8a63-6f57b4f24c7e

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution (r s : ℕ) :
    (rectanglePrimal r s).toSimpleGraph =
      SimpleGraph.pathGraph r □ SimpleGraph.pathGraph s := by
  ext p q
  constructor
  · rintro ⟨_hpq, e, he⟩
    cases e with
    | horizontal e =>
        change s(horizontalPrimalLeft e, horizontalPrimalRight e) = s(p, q) at he
        rcases Sym2.eq_iff.mp he with he | he
        · rcases he with ⟨rfl, rfl⟩
          exact Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩
        · rcases he with ⟨rfl, rfl⟩
          exact Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), rfl⟩
    | vertical e =>
        change s(verticalPrimalBottom e, verticalPrimalTop e) = s(p, q) at he
        rcases Sym2.eq_iff.mp he with he | he
        · rcases he with ⟨rfl, rfl⟩
          exact Or.inr ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩
        · rcases he with ⟨rfl, rfl⟩
          exact Or.inr ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), rfl⟩
  · intro hpq
    have hpqne : p ≠ q := hpq.ne
    refine ⟨hpqne, ?_⟩
    rcases hpq with hpq | hpq
    · rcases hpq with ⟨horiz, hsecond⟩
      rcases SimpleGraph.pathGraph_adj.mp horiz with hright | hleft
      · let e : HorizontalEdge r s :=
          ⟨⟨p.1.1, by have := q.1.2; omega⟩, p.2⟩
        refine ⟨.horizontal e, ?_⟩
        change s(horizontalPrimalLeft e, horizontalPrimalRight e) = s(p, q)
        have hpLeft : horizontalPrimalLeft e = p := by
          apply Prod.ext
          · apply Fin.ext
            rfl
          · rfl
        have hqRight : horizontalPrimalRight e = q := by
          apply Prod.ext
          · apply Fin.ext
            exact hright
          · exact hsecond
        rw [hpLeft, hqRight]
      · let e : HorizontalEdge r s :=
          ⟨⟨q.1.1, by have := p.1.2; omega⟩, q.2⟩
        refine ⟨.horizontal e, ?_⟩
        change s(horizontalPrimalLeft e, horizontalPrimalRight e) = s(p, q)
        have hqLeft : horizontalPrimalLeft e = q := by
          apply Prod.ext
          · apply Fin.ext
            rfl
          · rfl
        have hpRight : horizontalPrimalRight e = p := by
          apply Prod.ext
          · apply Fin.ext
            exact hleft
          · exact hsecond.symm
        rw [hqLeft, hpRight, Sym2.eq_swap]
    · rcases hpq with ⟨vert, hfirst⟩
      rcases SimpleGraph.pathGraph_adj.mp vert with hup | hdown
      · let e : VerticalEdge r s :=
          ⟨p.1, ⟨p.2.1, by have := q.2.2; omega⟩⟩
        refine ⟨.vertical e, ?_⟩
        change s(verticalPrimalBottom e, verticalPrimalTop e) = s(p, q)
        have hpBottom : verticalPrimalBottom e = p := by
          apply Prod.ext
          · rfl
          · apply Fin.ext
            rfl
        have hqTop : verticalPrimalTop e = q := by
          apply Prod.ext
          · exact hfirst
          · apply Fin.ext
            exact hup
        rw [hpBottom, hqTop]
      · let e : VerticalEdge r s :=
          ⟨q.1, ⟨q.2.1, by have := p.2.2; omega⟩⟩
        refine ⟨.vertical e, ?_⟩
        change s(verticalPrimalBottom e, verticalPrimalTop e) = s(p, q)
        have hqBottom : verticalPrimalBottom e = q := by
          apply Prod.ext
          · rfl
          · apply Fin.ext
            rfl
        have hpTop : verticalPrimalTop e = p := by
          apply Prod.ext
          · exact hfirst.symm
          · apply Fin.ext
            exact hdown
        rw [hqBottom, hpTop, Sym2.eq_swap]
end SquareMaximality.Dual
