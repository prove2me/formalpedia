-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundQ2.mem_directedEdges
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-26T19:53:28.52288+00:00
-- url     : https://prove2.me/submissions/0be2a42c-7528-4d78-a687-3cf0344505bf

import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_d5.hex_82.Def_Sensitivity213981Formal_Q2EnumerationBridge
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


namespace Sensitivity213981Formal
section
/-
Canonical numbering and actual tournament-degree bridge for the executable
q2 enumerator.  This connects combinatorial coverage to finite tournaments,
without replacing sensitivity charging by numerical assumptions.
-/


set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ThreeBoundQ2
open scoped Classical BigOperators



@[simp] theorem mem_edges {n : ℕ} (i j : Fin n) :
    (i,j) ∈ edges n ↔ i <  j := by
  simp [edges]







theorem directedEdges_map {V : Type} (es : List (V × V)) (d : V × V → Bool) :
    directedEdges es (es.map d) = es.map (fun e => if d e then e.swap else e) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      change (if d e then e.swap else e) :: directedEdges es (es.map d) =
        (if d e then e.swap else e) :: es.map (fun e => if d e then e.swap else e)
      rw [ih]

theorem directedEdges_orientation {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    directedEdges (edges n) (orientationBits R) = (edges n).map (orientEdge R) := by
  unfold orientationBits
  rw [directedEdges_map]
  congr 1
  funext e
  simp [orientEdge]





theorem mem_directedEdges {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hR : TournamentHighRows.IsTournament R) (v w : Fin n) :
    (v,w) ∈ directedEdges (edges n) (orientationBits R) ↔ R v w := by
  rw [directedEdges_orientation, List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩, he, hj⟩
    have hij := (mem_edges i j).1 he
    by_cases hr : R j i
    · simp only [orientEdge, hr, ↓reduceIte, Prod.swap, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl,rfl⟩
      exact hr
    · simp only [orientEdge, hr, ↓reduceIte, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl,rfl⟩
      exact (hR.orient _ _ (ne_of_lt hij)).2 hr
  · intro hvw
    have hvwne : v ≠ w := by
      intro h
      subst w
      exact hR.loopless v hvw
    rcases lt_or_gt_of_ne hvwne with hlt | hgt
    · have hnot : ¬ R w v := (hR.orient v w hvwne).1 hvw
      exact ⟨(v,w), (mem_edges v w).2 hlt, by simp [orientEdge, hnot]⟩
    · exact ⟨(w,v), (mem_edges w v).2 hgt, by simp [orientEdge, hvw]⟩











end ThreeBoundQ2





end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
∀ {n : Nat} (R : Fin n → Fin n → Prop) [inst : @DecidableRel.{1, 1} (Fin n) (Fin n) R]
  (hR : @Sensitivity213981Formal.TournamentHighRows.IsTournament (Fin n) R) (v w : Fin n),
  Iff
    (@Membership.mem.{0, 0} (Prod.{0, 0} (Fin n) (Fin n)) (List.{0} (Prod.{0, 0} (Fin n) (Fin n)))
      (@List.instMembership.{0} (Prod.{0, 0} (Fin n) (Fin n)))
      (@Sensitivity213981Formal.ThreeBoundQ2.directedEdges (Fin n) (Sensitivity213981Formal.ThreeBoundQ2.edges n)
        (@Sensitivity213981Formal.ThreeBoundQ2.orientationBits n R inst))
      (@Prod.mk.{0, 0} (Fin n) (Fin n) v w))
    (R v w) := @Sensitivity213981Formal.ThreeBoundQ2.mem_directedEdges
