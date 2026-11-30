-- Prove2me | Theorems.hex_46.hex_6f.Thm_MinimaxAltRegret_Main_disk_round_expectation
-- name    : MinimaxAltRegret.Main.disk_round_expectation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:40.488776+00:00
-- url     : https://prove2.me/theorems/466f167c-01cc-5db3-aaf0-b0f191e0e0d6
-- title:
--   A single round of the disk construction costs at least p/2 in expectation
-- statement:
--   Let $w=(\cos\varphi,\sin\varphi)$, $\delta>0$ and $p=\delta/(1+\delta)$. For every point $x$ of the unit disk,
--
--   $$p\,H^{(2)}_{w,\delta}(x)+(1-p)\,H^{(1)}_w(x)\;\ge\;\frac p2 .$$
--
--   Writing $s=1-\langle w,x\rangle$, the left side equals $p/2$ when $s\le\delta$, and when $s\ge\delta$ the $H^{(1)}$ term alone contributes $(1-p)\delta/2=p/2$. Since the loss of a round is $H^{(2)}$ with probability $p$ independently of the learner's current action, this is the per-round bound behind Eq. (32): no action can avoid an expected loss of $p/2$.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 17 (PDF p. 18), the computation preceding Eq. (32)

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_round_expectation (φ δ : ℝ) (hδ : 0 < δ) (x : Point 2) (hx : x ∈ unitDisk) :
    (δ / (1 + δ)) / 2 ≤
      (δ / (1 + δ)) * diskH2 φ δ x + (1 - δ / (1 + δ)) * diskH1 φ x := by sorry
end MinimaxAltRegret.Main
