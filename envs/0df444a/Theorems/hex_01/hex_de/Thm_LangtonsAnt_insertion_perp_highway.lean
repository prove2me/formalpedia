-- Prove2me | Theorems.hex_01.hex_de.Thm_LangtonsAnt_insertion_perp_highway
-- name    : LangtonsAnt.insertion_perp_highway
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.385678+00:00
-- url     : https://prove2.me/theorems/01de9d39-5c25-5bcd-9150-aeea7a04ea3d
-- title:
--   Highway insertion for two perpendicular corridor stretches
-- statement:
--   Let $L_1, L_2 : \mathrm{Leveling}$ be perpendicular levelings ($\mathrm{Perp}(L_1, L_2)$, meaning $L_1.\mathrm{lev}(z + L_2.u) = L_1.\mathrm{lev}(z)$ and $L_2.\mathrm{lev}(z + L_1.u) = L_2.\mathrm{lev}(z)$ for all $z$), let $P > 0$, and let $n_1, n_2 \in \mathbb{N}$. Assume a base-run perpendicular guard $\mathrm{GuardedPerp}(L_1, L_2, P, \sigma, s_1, s_2, \tau, a, b, m_1, m_2)$ from initial state $\sigma$ and seams $s_1, s_2 \in \mathbb{Z}$ to terminal state $\tau$ and seams $a, b \in \mathbb{Z}$ with $m_1, m_2 \in \mathbb{N}$ crossings, together with a terminal highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ with $Q > 0$ whose region $R$ lies entirely on one side of $a$ under $L_1$ ($(\forall z \in R,\; L_1.\mathrm{lev}(z) < a) \lor (\forall z \in R,\; a \le L_1.\mathrm{lev}(z))$) and entirely on one side of $b$ under $L_2$ ($(\forall z \in R,\; L_2.\mathrm{lev}(z) < b) \lor (\forall z \in R,\; b \le L_2.\mathrm{lev}(z))$). Then the doubly stretched state eventually enters the period-$Q$, drift-$w$ highway:
--
--   $$\exists K \in \mathbb{N},\; \forall j \in \mathbb{N}, \quad \bigl(\mathrm{run}(K + j + Q, \mathrm{stretchN}(L_1, s_1, n_1, \mathrm{stretchN}(L_2, s_2, n_2, \sigma)))\bigr).\mathrm{pos} = \bigl(\mathrm{run}(K + j, \mathrm{stretchN}(L_1, s_1, n_1, \mathrm{stretchN}(L_2, s_2, n_2, \sigma)))\bigr).\mathrm{pos} + w.$$
--
--   This is Theorem 3.8 for perpendicular stretches, certifying infinite two-parameter families from hypotheses stated exclusively on a single base run.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1874–1885).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1874-L1885

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion_perp_highway {L₁ L₂ : Leveling} (hperp : Perp L₁ L₂) {P : Nat} (hP : 0 < P)
    (n₁ n₂ : Nat) {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPerp L₁ L₂ P σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ)
    (h₁ : (∀ z, R z → L₁.lev z < a) ∨ (∀ z, R z → a ≤ L₁.lev z))
    (h₂ : (∀ z, R z → L₂.lev z < b) ∨ (∀ z, R z → b ≤ L₂.lev z)) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos + w := by sorry
