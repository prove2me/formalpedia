-- Prove2me | Theorems.hex_2b.hex_ee.Thm_MinDegST_Red_parse_spec
-- name    : MinDegST.Red.parse_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:38.080163+00:00
-- url     : https://prove2.me/theorems/2bee0790-c407-5f80-9adb-e56672d5e0f6
-- title:
--   Specification of the parser of the degree-reduction program
-- statement:
--   Given the relocated input holding the local data of a region and an empty list heap, `parse` terminates in time linear in the numbers of nodes, graph edges and forest edges, and builds the adjacency lists of the graph and the forest, stores the forest degrees, and loads $k$, the root, the node to be reduced and the position of the forest edges into registers.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.4

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem parse_spec {V n H0 B Len : ℕ}
    {k u r : ℕ} {tl vs : List ℕ} {dF : ℕ → ℕ} {gs fs : List (ℕ × ℕ)} {I : List ℕ}
    {σ : Regs} (lay : Lay V n H0 B Len I σ) (hI : I = input4 n k u vs dF gs fs)
    (hr : vs = r :: tl) (hvs : ∀ v ∈ vs, v < n) (hgs : ∀ e ∈ gs, e.1 < n ∧ e.2 < n)
    (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n) (h1 : σ 1 = (B : ℤ))
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ) :
    Runs V parse σ (fun t σ' => t ≤ 10 * vs.length + 24 * gs.length + 24 * fs.length + 40 ∧
      QKeep n H0 σ σ' ∧
      Heap n H0 (H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length) (eadj gs) (eadj fs) σ' ∧
      (∀ v ∈ vs, σ' (H0 + 2 * n + v) = (dF v : ℤ)) ∧ σ' 24 = (k : ℤ) ∧ σ' 25 = (r : ℤ) ∧
      σ' 110 = (u : ℤ) ∧ σ' 112 = (fs.length : ℤ) ∧
      σ' 111 = ((B + 1 + (I.length - 2 * fs.length) : ℕ) : ℤ) ∧
      (∀ a, H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length ≤ a → σ' a = σ a)) := by sorry

end MinDegST.Red
