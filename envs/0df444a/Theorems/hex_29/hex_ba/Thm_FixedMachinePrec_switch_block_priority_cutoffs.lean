-- Prove2me | Theorems.hex_29.hex_ba.Thm_FixedMachinePrec_switch_block_priority_cutoffs
-- name    : FixedMachinePrec.switch_block_priority_cutoffs
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T07:54:13.71231+00:00
-- url     : https://prove2.me/theorems/29ba4231-94ca-59f6-8137-00183caa54f8
-- title:
--   Four priority blocks and the two flat carry formulas after a switch
-- statement:
--   A switched qualifier list consists of a historical set cut by a rank suffix, followed by a companion upset. Assume the historical set covers the domain outside the companion and qualifying jobs in the domain belong to the right ideal. There is a precedence-extending priority list of the four ordered blocks: nonqualifiers in the right ideal, first-only qualifiers, companion qualifiers, and jobs outside the right ideal. Through the two qualifier blocks every cutoff equals the right ideal on the domain minus either the union or intersection of the companion with a rank suffix.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem switch_block_priority_cutoffs {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W P G D : Finset (Fin N)) (h : ℕ) (hh : h ≤ N+1)
    (hpP : IsIdealIn p Finset.univ P) (upD : ∀ x ∈ D, ∀ y, p x y → y ∈ D)
    (birth : W \ D ⊆ G) :
    let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
    (W ∩ Q ⊆ P) →
    ∃ (A B C T : List (Fin N)),
      let pri := A ++ B ++ C ++ T
      IsPriorityList p W pri ∧
      A.toFinset = (W ∩ P) \ Q ∧ B.toFinset = (W ∩ Q) \ D ∧ C.toFinset = W ∩ D ∧ T.toFinset = W \ P ∧
      (∀ l ∈ [A,B,C,T], l.Pairwise (fun x y => rank x < rank y)) ∧
      priorityPrefix pri A.length = (W ∩ P) \ Q ∧ priorityPrefix pri (A.length+B.length+C.length) = W ∩ P ∧
      (∀ j, A.length ≤ j → j ≤ A.length+B.length+C.length → ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧
        (priorityPrefix pri j = (W ∩ P) \ (D ∪ Atom.rankSuffixSet rank t) ∨
         priorityPrefix pri j = (W ∩ P) \ (D ∩ Atom.rankSuffixSet rank t))) := by sorry

end FixedMachinePrec
