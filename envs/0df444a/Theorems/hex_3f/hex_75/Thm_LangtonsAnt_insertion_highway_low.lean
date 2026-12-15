-- Prove2me | Theorems.hex_3f.hex_75.Thm_LangtonsAnt_insertion_highway_low
-- name    : LangtonsAnt.insertion_highway_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.693053+00:00
-- url     : https://prove2.me/theorems/3f75bc4d-b002-50ae-8bde-c78673112037
-- title:
--   Single-corridor highway insertion for certificates below the seam
-- statement:
--   Let $L : \mathrm{Leveling}$, $P > 0$, and $n \in \mathbb{N}$. Suppose $\mathrm{Guarded}(L, P, \sigma, s, \tau, s', m)$ witnesses a guarded single-corridor derivation from state $\sigma$ at seam $s$ to state $\tau$ at seam $s'$ with $m$ crossings. Let $Q > 0$, $w \in \mathbb{Z}^2$, and $R \subseteq \mathbb{Z}^2$ form a Highway Lemma certificate for $\tau$ ($\forall z \in R,\; z + w \in R$; $\forall j < Q,\; (\mathrm{run}(j, \tau)).\mathrm{pos} \in R$; $(\mathrm{run}(Q, \tau)).\mathrm{dir} = \tau.\mathrm{dir}$; $(\mathrm{run}(Q, \tau)).\mathrm{pos} = \tau.\mathrm{pos} + w$; $\forall z \in R,\; (\mathrm{run}(Q, \tau)).\mathrm{col}(z + w) = \tau.\mathrm{col}(z)$), and assume the entire region $R$ lies strictly below the terminal seam: $\forall z \in R,\; L.\mathrm{lev}(z) < s'$. Then the $n$-fold stretched state eventually enters the same period-$Q$, drift-$w$ highway:
--
--   $$\exists k \in \mathbb{N},\; \forall j \in \mathbb{N}, \quad (\mathrm{run}(k + j + Q, \mathrm{stretchN}(L, s, n, \sigma))).\mathrm{pos} = (\mathrm{run}(k + j, \mathrm{stretchN}(L, s, n, \sigma))).\mathrm{pos} + w.$$
--
--   This is the low-side case of Theorem 3.6(3), turning one guarded reference run into a highway proof for an entire one-parameter infinite family.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 786–806).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L786-L806

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion_highway_low {L : Leveling} {P : Nat} (hP : 0 < P) (n : Nat) {σ : State} {s : Int}
    {τ : State} {s' : Int} {m : Nat} (h : Guarded L P σ s τ s' m)
    (Q : Nat) (w : Cell) (R : Cell → Prop) (hQ : 0 < Q)
    (hR : ∀ z, R z → R (z + w))
    (hpath : ∀ j, j < Q → R (run j τ).pos)
    (hdir : (run Q τ).dir = τ.dir)
    (hpos : (run Q τ).pos = τ.pos + w)
    (hcol : ∀ z, R z → (run Q τ).col (z + w) = τ.col z)
    (hside : ∀ z, R z → L.lev z < s') :
    ∃ k, ∀ j, (run (k + j + Q) (stretchN L s n σ)).pos = (run (k + j) (stretchN L s n σ)).pos + w := by sorry
