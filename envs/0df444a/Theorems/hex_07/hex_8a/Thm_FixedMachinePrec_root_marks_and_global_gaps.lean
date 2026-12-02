-- Prove2me | Theorems.hex_07.hex_8a.Thm_FixedMachinePrec_root_marks_and_global_gaps
-- name    : FixedMachinePrec.root_marks_and_global_gaps
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T13:14:54.730942+00:00
-- url     : https://prove2.me/theorems/078a255b-7c23-567c-a34a-1d62474563eb
-- title:
--   A bounded first hierarchy level for arbitrarily long full schedules
-- statement:
--   For every nonempty feasible full instance on at least three machines, choose a full schedule with strictly increasing actual marks from its first slot through its last. Every marked strict prefix has a three-leaf formula on the entire job set. Every consecutive pair separates a common rank cutoff, and every open gap, including the two exterior gaps, has a global formula of at most seven leaves. This constructs the first level for unrestricted instance sizes; it does not assert that the gaps recursively have such hierarchies.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7, root initialization and retained separator positions, §7.3.

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem root_marks_and_global_gaps {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hm : 3 ≤ m) (hN : 0 < N)
    (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (hf : ∃ S, IsFullSchedule p m Finset.univ S) :
    ∃ (S : List (Finset (Fin N))) (marks : List ℕ), IsFullSchedule p m Finset.univ S ∧
      marks.head? = some 1 ∧ marks.getLast? = some S.length ∧ marks.Pairwise (· < ·) ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length ∧ slotsBetween S 0 t ∈ family p rank m 3) ∧
      marks.IsChain (fun a b => ∃ k ≤ N, let L := Finset.univ.filter (fun x => rank x ≤ k)
        Separates p S L a ∧ Separates p S L b) ∧
      (∀ A ∈ gaps S marks, A ∈ family p rank m 7) := by sorry

end FixedMachinePrec
