-- Prove2me | Theorems.hex_39.hex_87.Thm_MinDegST_Reg_core_spec
-- name    : MinDegST.Reg.core_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:43.801797+00:00
-- url     : https://prove2.me/theorems/398770f5-8933-562c-9fdc-28c2508f74be
-- title:
--   Specification of the region procedure on one molecule
-- statement:
--   Given a molecule's static memory in a state whose per-node cells are clean, and an output pointer with room for $2|T|$ cells, `core` terminates within $20\cdot mc(n)\cdot wsum+40$ steps and writes at the output pointer an encoding of a list of duplicate-free nonempty node lists whose sets are distinct and form a final state of the merging procedure started from the singletons of the nodes of forest degree at most $k$. The output pointer and the region counter are advanced accordingly, and the other cells are unchanged.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem core_spec {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}
    (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) (h25 : σ 25 = (r : ℤ)) (h26 : σ 26 = (pr r : ℤ))
    (hst : ∀ v < n, v ∉ T → σ (H0 + 3 * n + v) ≠ (j : ℤ))
    (hup : ∀ v ∈ T, σ (H0 + 6 * n + v) = 0) (hmhd : ∀ v ∈ T, σ (H0 + 11 * n + v) = 0)
    {wp c0 : ℕ} (h22 : σ 22 = (wp : ℤ)) (h23 : σ 23 = (c0 : ℤ)) (hwp : H0 + 13 * n ≤ wp)
    (hroom : wp + 2 * T.card ≤ H0 + 15 * n + 8) (hc0 : c0 ≤ 2 * n) :
    Runs V core σ (fun t σ' => t ≤ 20 * mc n * wsum T adj fl + 40 ∧ CFrame n H0 T wp σ σ' ∧
      (∀ v ∈ T, σ' (H0 + 3 * n + v) = (j : ℤ)) ∧
      ∃ L : List (List ℕ), (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
        Outcome adj path (init T (fun v => dF v ≤ k)) (L.map List.toFinset).toFinset ∧
        (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v ∈ T) ∧ (enc L).length ≤ 2 * T.card ∧ L.length ≤ T.card ∧
        Seg σ' wp (enc L) ∧ σ' 22 = ((wp + (enc L).length : ℕ) : ℤ) ∧
        σ' 23 = ((c0 + L.length : ℕ) : ℤ)) := by sorry

end MinDegST.Reg
