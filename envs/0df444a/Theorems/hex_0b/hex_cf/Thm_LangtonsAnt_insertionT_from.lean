-- Prove2me | Theorems.hex_0b.hex_cf.Thm_LangtonsAnt_insertionT_from
-- name    : LangtonsAnt.insertionT_from
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.847285+00:00
-- url     : https://prove2.me/theorems/0bcff30c-c0d2-5227-92b7-f524bdbba1f5
-- title:
--   Timed Insertion Theorem for a two-segment split guard (Formula 4.1)
-- statement:
--   Let $L$ be a leveling, $P > 0$, $n \in \mathbb{N}$, $\sigma, \tau_0, \tau$ be states, $s, s_0, s' \in \mathbb{Z}$, $k_0, m_0, k, m \in \mathbb{N}$, and $V_0, V : \mathrm{Cell} \to \mathrm{Prop}$. Suppose two timed guards concatenate at $(\tau_0, s_0)$: `GuardedT L P n σ s k₀ τ₀ s₀ m₀ V₀` and `GuardedT L P n τ₀ s₀ k τ s' m V`. Let $T_0 = k_0 + Pnm_0$ and $T_1 = k + Pnm$. Then:
--
--   $$\mathrm{run}_{T_0 + T_1}(\mathrm{stretchN}_{L, s, n}(\sigma)) = \mathrm{stretchN}_{L, s', n}(\tau) \;\land\; \forall t < T_1,\; V\!\left((\mathrm{run}_{T_0 + t}(\mathrm{stretchN}_{L, s, n}(\sigma))).\mathrm{pos}\right).$$
--
--   This formalizes Formula (4.1), isolating the cells visited after a prescribed first-contact time $T_0$ inside the second segment's cell set $V$ alone.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.insertionT_from` in `LangtonsAnt.Timed` (lines 147–162).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Timed.lean#L147-L162

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
open LangtonsAnt

theorem LangtonsAnt.insertionT_from {L : Leveling} {P : Nat} (hP : 0 < P) {n : Nat} {σ : State} {s : Int}
    {k₀ : Nat} {τ₀ : State} {s₀ : Int} {m₀ : Nat} {V₀ : Cell → Prop}
    {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop}
    (h₀ : GuardedT L P n σ s k₀ τ₀ s₀ m₀ V₀) (h : GuardedT L P n τ₀ s₀ k τ s' m V) :
    run (k₀ + P * n * m₀ + (k + P * n * m)) (stretchN L s n σ) = stretchN L s' n τ ∧
      ∀ t, t < k + P * n * m → V (run (k₀ + P * n * m₀ + t) (stretchN L s n σ)).pos := by sorry
