-- Prove2me | Theorems.hex_19.hex_4e.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_20_25
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_20_25
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:20.323994+00:00
-- url     : https://prove2.me/theorems/194ec0fb-9ebe-41f5-b11a-daceb87ad394
-- title:
--   Lemmas 4.4.20–4.4.25: the d-, u- and Type 9 interplay
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   Lemmas 4.4.20–4.4.25 of the dissertation, for $\kappa\in\{0,1\}$; $U^\kappa$ denotes the Type 9 condition `unnat9 D c κ` (the nodes $y^\kappa_j,z^\kappa_j$ are biased to their unnatural values iff $U^\kappa$ holds).
--
--   1. (Lemma 4.4.20) If $\mathrm{col}(d^\kappa)=1$, $\mathrm{col}(d^{\bar\kappa})=0$ and $\neg U^\kappa$, then $\mathrm{col}(y^\kappa_1)=1$.
--   2. (Lemma 4.4.21) If $\mathrm{col}(y^\kappa_1)=\mathrm{col}(u^\kappa)=0$ and $\mathrm{col}(u^{\bar\kappa})=1$, then $\mathrm{col}(d^\kappa)=1$ and $\mathrm{col}(d^{\bar\kappa})=0$.
--   3. (Lemma 4.4.22) If $\mathrm{col}(y^\kappa_1)=\mathrm{col}(u^{\bar\kappa})=0$ and $\mathrm{col}(y^{\bar\kappa}_1)=\mathrm{col}(u^\kappa)=\mathrm{col}(y^{\bar\kappa}_0)=1$, then $\mathrm{col}(d^{\bar\kappa})=0$.
--   4. (Lemma 4.4.23) If $\mathrm{col}(y^\kappa_1)=1$ and $\neg U^\kappa$, then $\mathrm{col}(z^\kappa_1)=\mathrm{col}(z^\kappa_0)=0$ and $\mathrm{col}(y^\kappa_0)=1$.
--   5. (Lemma 4.4.24) If $\mathrm{col}(d^\kappa)=1$ and $\mathrm{col}(d^{\bar\kappa})=0$, then $\neg U^\kappa$.
--   6. (Lemma 4.4.25) If $\mathrm{col}(y^\kappa_{2i-1})=1$ and $\mathrm{col}(\alpha^\kappa_{i,j})\ne\mathrm{col}(I_j(g^\kappa_i))$ for all $1\le i\le 2m$, $j\in\{1,2\}$, then $\mathrm{col}(u^\kappa_{i,14})=\mathrm{col}(g^\kappa_i)$ and $\mathrm{col}(u^\kappa_{i,16})=\mathrm{col}(\hat g^\kappa_i)$ for all $1\le i\le m$, where $\hat g^\kappa_i=g^\kappa_{m+i}$.
--
--   The overlines of $\kappa$ are lost in the text version of the dissertation; they are reconstructed from Figures 4.4–4.8 and from the use of the lemmas on pp.115–118.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemmas 4.4.20–4.4.25, pp.113–115

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_20_25 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2,
      (BNet.blk c (vd κ) = true → BNet.blk c (vd (1 - κ)) = false → unnat9 D c κ = false →
        BNet.blk c (vy D κ 1) = true) ∧
      (BNet.blk c (vy D κ 1) = false → BNet.blk c (vU κ) = false → BNet.blk c (vU (1 - κ)) = true →
        BNet.blk c (vd κ) = true ∧ BNet.blk c (vd (1 - κ)) = false) ∧
      (BNet.blk c (vy D κ 1) = false → BNet.blk c (vU (1 - κ)) = false → BNet.blk c (vy D (1 - κ) 1) = true →
        BNet.blk c (vU κ) = true → BNet.blk c (vy D (1 - κ) 0) = true → BNet.blk c (vd (1 - κ)) = false) ∧
      (BNet.blk c (vy D κ 1) = true → unnat9 D c κ = false →
        BNet.blk c (vz D κ 1) = false ∧ BNet.blk c (vz D κ 0) = false ∧ BNet.blk c (vy D κ 0) = true) ∧
      (BNet.blk c (vd κ) = true → BNet.blk c (vd (1 - κ)) = false → unnat9 D c κ = false) ∧
      ((∀ i, 1 ≤ i → i ≤ 2 * D.m → BNet.blk c (vy D κ (2 * i - 1)) = true ∧
          BNet.blk c (vg D κ i 1) = !refBlk D c κ (D.inp i).1 ∧ BNet.blk c (vg D κ i 2) = !refBlk D c κ (D.inp i).2) →
        ∀ i, 1 ≤ i → i ≤ D.m → BNet.blk c (vu D κ i 14) = BNet.blk c (vg D κ i 0) ∧
          BNet.blk c (vu D κ i 16) = BNet.blk c (vg D κ (D.m + i) 0)) := by sorry
