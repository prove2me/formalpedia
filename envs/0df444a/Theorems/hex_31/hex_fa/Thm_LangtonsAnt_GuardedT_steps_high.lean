-- Prove2me | Theorems.hex_31.hex_fa.Thm_LangtonsAnt_GuardedT_steps_high
-- name    : LangtonsAnt.GuardedT.steps_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:22.359686+00:00
-- url     : https://prove2.me/theorems/31fa0e3b-0688-5736-ad32-b44875c7bb36
-- title:
--   Extending a timed guard across $j$ steps at or above the seam
-- statement:
--   Let $L$ be a leveling, $P, n, k, m, j \in \mathbb{N}$, $\sigma, \tau$ be states, $s_0, s \in \mathbb{Z}$, and $V : \mathrm{Cell} \to \mathrm{Prop}$. Given a timed guard `GuardedT L P n σ s₀ k τ s m V` such that $s \le L.\mathrm{lev}((\mathrm{run}_i(\tau)).\mathrm{pos})$ for every $i \le j$, the guard extends across all $j$ steps with $n \cdot L.u$-shifted visited cells:
--
--   $$\mathrm{GuardedT}\; L\; P\; n\; \sigma\; s_0\; (k + j)\; (\mathrm{run}_j(\tau))\; s\; m\; \left(\lambda z.\; V(z) \lor \exists i < j,\; z = (\mathrm{run}_i(\tau)).\mathrm{pos} + n \cdot L.u\right).$$
--
--   This packages an entire high-side trajectory segment into one timed guard transition.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.GuardedT.steps_high` in `LangtonsAnt.Timed` (lines 190–209).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Timed.lean#L190-L209

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
open LangtonsAnt

theorem LangtonsAnt.GuardedT.steps_high {L : Leveling} {P n : Nat} {σ : State} {s₀ : Int} {k : Nat} {τ : State}
    {s : Int} {m : Nat} {V : Cell → Prop} (hg : GuardedT L P n σ s₀ k τ s m V) :
    ∀ (j : Nat), (∀ i, i ≤ j → s ≤ L.lev (run i τ).pos) →
      GuardedT L P n σ s₀ (k + j) (run j τ) s m
        (fun z => V z ∨ ∃ i, i < j ∧ z = (run i τ).pos + Cell.nsmul n L.u) := by sorry
