-- Prove2me | Theorems.hex_2a.hex_36.Thm_LangtonsAnt_run_stretchN_high
-- name    : LangtonsAnt.run_stretchN_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.462588+00:00
-- url     : https://prove2.me/theorems/2a36e047-c7f4-50ce-8466-dc0c142d27ce
-- title:
--   High-side run commutation with $n$-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, and $k \in \mathbb{N}$. For every $n \in \mathbb{N}$ and state $\sigma : \mathrm{State}$, if the ant remains at or above the seam at every step $i \le k$, i.e., $\forall i \le k,\; s \le L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos})$, then $k$ steps commute with $n$-fold stretching at $s$:
--
--   $$\mathrm{run}(k, \mathrm{stretchN}(L, s, n, \sigma)) = \mathrm{stretchN}(L, s, n, \mathrm{run}(k, \sigma)).$$
--
--   This is the high-side half of Lemma 3.2, enabling arbitrary insertions behind a high-side trajectory segment.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 264–277).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L264-L277

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.run_stretchN_high (L : Leveling) (s : Int) (k : Nat) :
    ∀ (n : Nat) (σ : State), (∀ i, i ≤ k → s ≤ L.lev (run i σ).pos) →
      run k (stretchN L s n σ) = stretchN L s n (run k σ) := by sorry
