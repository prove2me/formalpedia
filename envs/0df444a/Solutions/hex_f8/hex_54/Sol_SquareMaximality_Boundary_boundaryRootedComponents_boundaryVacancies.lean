-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryRootedComponents_boundaryVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:17:37.961216+00:00
-- url     : https://prove2.me/submissions/9ddf40c0-0e27-41f5-9b03-9f31fd80fcab

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Theorems.hex_27.hex_f3.Thm_SquareMaximality_Boundary_boundaryRootedComponents_of_kingComponents
import Theorems.hex_97.hex_f1.Thm_SquareMaximality_Boundary_boundaryVacancies_subset
import Theorems.hex_6c.hex_44.Thm_SquareMaximality_Boundary_isBoundaryAttached_of_reachable

section
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
private theorem boundaryReachable_lift
    {R S : ℕ} {V : Finset LatticePoint} {p q : {z // z ∈ V}}
    (hp : IsBoundaryAttached R S V p.1)
    (w : (kingGraph V).Walk p q) :
    ∃ q' : {z // z ∈ boundaryVacancies R S V}, q'.1 = q.1 ∧
      (kingGraph (boundaryVacancies R S V)).Reachable
        (asBoundaryVacancy hp) q' := by
  induction w with
  | nil =>
      exact ⟨asBoundaryVacancy hp, rfl,
        SimpleGraph.Reachable.refl _⟩
  | @cons u v q huv w ih =>
      have hpv : IsBoundaryAttached R S V v.1 :=
        isBoundaryAttached_of_reachable hp huv.reachable
      rcases ih hpv with ⟨q', hq', hvq⟩
      let u' : {z // z ∈ boundaryVacancies R S V} :=
        asBoundaryVacancy hp
      let v' : {z // z ∈ boundaryVacancies R S V} :=
        asBoundaryVacancy hpv
      have huv' : (kingGraph (boundaryVacancies R S V)).Adj u' v' := by
        rw [kingGraph_adj_iff]
        exact (kingGraph_adj_iff u v).mp huv
      exact ⟨q', hq', huv'.reachable.trans hvq⟩
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint} (hV : V ⊆ grid R S) :
    BoundaryRootedComponents R S (boundaryVacancies R S V) := by
  apply boundaryRootedComponents_of_kingComponents
  · exact fun _ hp => hV (boundaryVacancies_subset R S V hp)
  · intro p
    have hpAttach : IsBoundaryAttached R S V p.1 := mem_boundaryVacancies.mp p.2
    rcases hpAttach with ⟨hpV, q, hqPerim, hpq⟩
    rcases hpq with ⟨w⟩
    rcases boundaryReachable_lift (p := ⟨p.1, hpV⟩)
        (q := q) (mem_boundaryVacancies.mp p.2) w with ⟨q', hq', hpq'⟩
    exact ⟨q', hq' ▸ hqPerim, hpq'⟩
end SquareMaximality.Boundary
