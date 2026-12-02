-- Prove2me | Theorems.hex_29.hex_4e.Thm_FixedMachinePrec_flat_carries_along_refinements
-- name    : FixedMachinePrec.flat_carries_along_refinements
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T09:45:09.59315+00:00
-- url     : https://prove2.me/theorems/294e8f74-599e-5d95-92b7-7c4d7d97ffb1
-- title:
--   Flat suffix unions survive arbitrary chains of carries, injections and pruning
-- statement:
--   Start a switched group with the exact historical entry intersected with a rank suffix, its rank-suffix flat representative, and the companion on both sides. Suppose the historical predicate covers the birth domain outside the companion. At each refinement restrict to a subdomain, drop a prefix of entries, intersect the first retained entry on each side with the same new rank suffix, append a pair agreeing on that subdomain, and prune whole pairs whose exact entry misses it. After any finite number of such steps, the exact and flat sides agree on the current domain for every suffix union, including after another threshold restriction. They need not agree on exterior jobs or for individual entries.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem flat_carries_along_refinements {N : ℕ} (rank : Fin N → ℕ) (V G D : Finset (Fin N)) (h : ℕ) (birth : V \ D ⊆ G) :
    let pair := fun (E F : Finset (Fin N)) => (E,F)
    let rs := fun t => Atom.rankSuffixSet rank t
    let init := [pair (G ∩ rs h) (rs h),pair D D]
    let trim := fun (l : List (Finset (Fin N) × Finset (Fin N))) (i t : ℕ) => match l.drop i with
      | [] => [] | (a,b)::tail => (a ∩ rs t,b ∩ rs t)::tail
    let prune := fun (W : Finset (Fin N)) (l : List (Finset (Fin N) × Finset (Fin N))) => l.filter (fun e => (e.1 ∩ W).Nonempty)
    let step := fun (u v : Finset (Fin N) × List (Finset (Fin N) × Finset (Fin N))) =>
      v.1 ⊆ u.1 ∧ ∃ (i t : ℕ) (I F : Finset (Fin N)), (∀ x∈v.1, x∈I ↔ x∈F) ∧ v.2=prune v.1 (trim u.2 i t ++ [pair I F])
    ∀ W l, Relation.ReflTransGen step (V,init) (W,l) →
      (∀ i x, x∈W → ((∃ e∈l.drop i, x∈e.1) ↔ ∃ e∈l.drop i, x∈e.2)) ∧
      ∀ i t x, x∈W → ((∃ e∈trim l i t, x∈e.1) ↔ ∃ e∈trim l i t, x∈e.2) := by sorry

end FixedMachinePrec
