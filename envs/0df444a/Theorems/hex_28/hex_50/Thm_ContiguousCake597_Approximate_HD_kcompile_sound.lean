-- Prove2me | Theorems.hex_28.hex_50.Thm_ContiguousCake597_Approximate_HD_kcompile_sound
-- name    : ContiguousCake597.Approximate.HD.kcompile_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:50.248328+00:00
-- url     : https://prove2.me/theorems/2850ff33-60c2-57f6-86c7-3e4762a2017d
-- title:
--   Threshold solutions of the compiled graph satisfy the network
-- statement:
--   Let $0\le\kappa<1/6$, let $\mathcal N$ be a well-formed Kleene gate network, and let $z$ be a $\kappa$-threshold solution of its compiled threshold graph. Decode each node $k$ as
--   $$x_k=\begin{cases}0 & z_{v_k}\le\kappa,\\ 1 & z_{v_k}\ge1-\kappa,\\ \bot&\text{otherwise,}\end{cases}$$
--   where $v_k$ is the node vertex of $k$. Then $x$ satisfies every gate of $\mathcal N$ in Kleene semantics. In particular, every PURIFY pair has at least one pure output.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.2 Lemmas 3.2–3.6 and §4.5.2 Theorem 4.23 / Figure 2, Corollary 2.3; cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_82.hex_8a.Def_ContiguousCake597_Approximate_HDKC

namespace ContiguousCake597.Approximate.HD

theorem kcompile_sound (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (gs : List KG) (h : KNetWF gs)
    (z : Fin (kcompile gs).n → ℝ) (hz : HZTractability.IsThresholdSol κ (kcompile gs) z) :
    KSat gs (fun k => dec κ (z (kidx gs k))) := by sorry

end ContiguousCake597.Approximate.HD
