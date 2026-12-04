-- Prove2me | Theorems.hex_14.hex_6d.Thm_MinDegST_Reg_bfs_spec
-- name    : MinDegST.Reg.bfs_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:43.749153+00:00
-- url     : https://prove2.me/theorems/146d5c52-06e1-546b-9d08-d9d621d3a54d
-- title:
--   Specification of the breadth-first search of a molecule
-- statement:
--   Given a molecule's static memory, with the root in register 25 and the root's parent code in register 26, `bfs` terminates within $\sum_{v\in T}(25\,|fl(v)|+20)+15$ steps, changes only its working registers and the per-node cells of nodes of the molecule's node set $T$, and writes a duplicate-free list of nodes whose set is $T$ together with their parent and depth data.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem bfs_spec {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}
    (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) (h25 : σ 25 = (r : ℤ)) (h26 : σ 26 = (pr r : ℤ)) :
    Runs V bfs σ (fun t σ' => t ≤ (∑ v ∈ T, (25 * (fl v).length + 20)) + 15 ∧
      BFrame n H0 T σ σ' ∧ ∃ ql : List ℕ, QMem n H0 j pr dep T ql σ' ∧ ql.toFinset = T) := by sorry

end MinDegST.Reg
