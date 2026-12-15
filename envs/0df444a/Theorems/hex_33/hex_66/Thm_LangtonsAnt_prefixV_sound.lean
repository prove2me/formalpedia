-- Prove2me | Theorems.hex_33.hex_66.Thm_LangtonsAnt_prefixV_sound
-- name    : LangtonsAnt.prefixV_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.985343+00:00
-- url     : https://prove2.me/theorems/3366925f-7de3-513a-826a-af47bdb91853
-- title:
--   Soundness of prefix block simulation with visited-cell entries
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be a parameter assignment, $\sigma : \mathrm{State}$ an initial state, $As_0 : \mathrm{List}\;\mathrm{Layer}$ an initial stack of stretch layers, and $V : \mathrm{Cell} \to \mathrm{Prop}$ a cell predicate. For any block count $n$, starting block index $B$, computable state $c$, stretch specifications $cs$, timed event queue $evs$, outputs $(c_0, cs_0, evs_0, ids, S, X)$, and clocks $k, K \in \mathbb{N}$, assume:
--
--   1. $\mathrm{prefixV}\;n\;B\;c\;cs\;evs = \mathrm{some}\;(c_0, cs_0, evs_0, ids, S, X)$;
--   2. $\forall z,\; \mathrm{Listed}\;\nu\;S\;z \implies V\;z$ and $\forall z,\; \mathrm{Listed}\;\nu\;X\;z \implies V\;z$;
--   3. $\mathrm{Reached}\;\sigma\;As_0\;V\;k\;c.\mathrm{abs}\;(\mathrm{layers}\;\nu\;cs)\;K$.
--
--   Then the reached invariant advances by $P \cdot n$ base steps (with $P = 104$) and $\mathrm{ins}\;\nu\;ids$ inserted crossing steps, and every step entry in $S$ is actually visited before the updated clock:
--
--   $$\mathrm{Reached}\;\sigma\;As_0\;V\;(k + P \cdot n)\;c_0.\mathrm{abs}\;(\mathrm{layers}\;\nu\;cs_0)\;(K + \mathrm{ins}\;\nu\;ids) \;\land\; \forall e \in S,\; \exists t < k + P \cdot n + (K + \mathrm{ins}\;\nu\;ids),\; (\mathrm{run}\;t\;(\mathrm{stack}\;As_0\;\sigma)).\mathrm{pos} = e.\mathrm{at}\;\nu\;0.$$
--
--   This tracks both visited-cell upper bounds and exact realization of pre-contact step entries across $n$ guarded prefix blocks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.ChainLists` (lines 90–152).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainLists.lean#L90-L152

import Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists
open LangtonsAnt

theorem LangtonsAnt.prefixV_sound (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {V : Cell → Prop} :
    ∀ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) (c₀ : CSt) (cs₀ : List Spec)
      (evs₀ : List (Nat × EvQ)) (ids : List (Nat × Nat)) (S X : List Entry) (k K : Nat),
      prefixV n B c cs evs = some (c₀, cs₀, evs₀, ids, S, X) →
      (∀ z, Listed ν S z → V z) → (∀ z, Listed ν X z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K →
      Reached σ As₀ V (k + P * n) c₀.abs (layers ν cs₀) (K + ins ν ids) ∧
      ∀ e, e ∈ S → ∃ t, t < k + P * n + (K + ins ν ids) ∧ (run t (stack As₀ σ)).pos = e.at ν 0 := by sorry
