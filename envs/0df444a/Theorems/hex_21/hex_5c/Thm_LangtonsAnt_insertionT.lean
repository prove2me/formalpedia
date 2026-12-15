-- Prove2me | Theorems.hex_21.hex_5c.Thm_LangtonsAnt_insertionT
-- name    : LangtonsAnt.insertionT
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:22.386434+00:00
-- url     : https://prove2.me/theorems/215c957d-8e4c-5cc4-bbee-fcdd86ba35c9
-- title:
--   Timed single-corridor Insertion Theorem with visited-cell bound
-- statement:
--   Let $L$ be a leveling, $P > 0$, $n, k, m \in \mathbb{N}$, $\sigma, \tau$ be states, $s, s' \in \mathbb{Z}$, and $V : \mathrm{Cell} \to \mathrm{Prop}$. Suppose `GuardedT L P n σ s k τ s' m V` holds (a timed single-corridor guard recording $k$ base steps, $m$ crossings, final seam $s'$, and cell set $V$). Then:
--
--   $$\mathrm{run}_k(\sigma) = \tau \;\land\; \mathrm{run}_{k + Pnm}(\mathrm{stretchN}_{L, s, n}(\sigma)) = \mathrm{stretchN}_{L, s', n}(\tau) \;\land\; \forall t < k + Pnm,\; V\!\left((\mathrm{run}_t(\mathrm{stretchN}_{L, s, n}(\sigma))).\mathrm{pos}\right).$$
--
--   This formalizes parts (1) and (2) of Theorem 3.6 with explicit step counts, enabling exact bookkeeping of when and where a stretched run visits cells.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.insertionT` in `LangtonsAnt.Timed` (lines 54–145).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Timed.lean#L54-L145

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
open LangtonsAnt

theorem LangtonsAnt.insertionT {L : Leveling} {P : Nat} (hP : 0 < P) {n : Nat} {σ : State} {s : Int}
    {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop}
    (h : GuardedT L P n σ s k τ s' m V) :
    run k σ = τ ∧ run (k + P * n * m) (stretchN L s n σ) = stretchN L s' n τ ∧
      ∀ t, t < k + P * n * m → V (run t (stretchN L s n σ)).pos := by sorry
