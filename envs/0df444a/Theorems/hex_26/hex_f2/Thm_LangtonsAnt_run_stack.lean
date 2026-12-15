-- Prove2me | Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
-- name    : LangtonsAnt.run_stack
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.135602+00:00
-- url     : https://prove2.me/theorems/26f265ca-dd78-5e03-8ff0-edd79ee670d1
-- title:
--   Commutation of $k$-step runs with a stacked multi-corridor stretch
-- statement:
--   Let $As$ be a list of corridor stretch layers (each layer $A = (L, s, n)$ comprising a leveling $L$, a seam $s \in \mathbb{Z}$, and an insertion multiplicity $n \in \mathbb{N}$), let $k \in \mathbb{N}$, and let $\sigma$ be a Langton's ant state. Suppose $As$ is `Stacked` (every layer $A$ has all layers inside it transparent on the four-level band $[A.s - 4, A.s)$) and every layer $A \in As$ satisfies `Safe A.L A.s k σ` (during the first $k$ steps from $\sigma$, either the ant stays strictly below $A.s - 4$ at every step $i < k$ and strictly below $A.s$ at step $k$, or it remains at or above $A.s$ for every $i \le k$). Then running $k$ steps commutes with applying the stack:
--
--   $$\mathrm{run}_k(\mathrm{stack}_{As}(\sigma)) = \mathrm{stack}_{As}(\mathrm{run}_k(\sigma)).$$
--
--   This generalizes Lemma 3.2 from a single stretch to an arbitrary stack of transparent corridors, justifying seam-free execution steps inside multi-corridor guards.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.run_stack` in `LangtonsAnt.StretchMany` (lines 276–286).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L276-L286

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.run_stack : ∀ {As : List Layer} (k : Nat) {σ : State}, Stacked As →
    All (fun A => Safe A.L A.s k σ) As → run k (stack As σ) = stack As (run k σ) := by sorry
