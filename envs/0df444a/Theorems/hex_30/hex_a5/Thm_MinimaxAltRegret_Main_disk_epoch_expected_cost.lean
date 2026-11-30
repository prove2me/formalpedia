-- Prove2me | Theorems.hex_30.hex_a5.Thm_MinimaxAltRegret_Main_disk_epoch_expected_cost
-- name    : MinimaxAltRegret.Main.disk_epoch_expected_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:38.209922+00:00
-- url     : https://prove2.me/theorems/30a5f8b2-ba9e-488b-b6dc-5752a6054d12
-- title:
--   Expected comparator loss of the epoch reference point (Eqs. (33)-(34))
-- statement:
--   In the random environment of Lemma B.1 with $J$ complete epochs inside the horizon $T$, let $v_k=w_{k+1}$ be the reference point after epoch $k<J$ and let $C_k(v)=2\sum_{t\in I_k}f_t(v)$ be the doubled comparator loss of a point $v$ on epoch $k$. Pathwise, $C_k(v_k)=(n_k-N_k)\,\delta_k\,\mathbf 1\{N_k\ge1\}$ (Eq. (33)), where $N_k\sim\mathrm{Binomial}(n_k,p_k)$ is the number of $H^{(2)}$ losses in the epoch. Consequently
--
--   $$\mathbb E[C_k(v_k)]\;=\;n_k\,\delta_k\Bigl((1-p_k)-(1-p_k)^{n_k}\Bigr).$$
--
--   This is the identity displayed before Eq. (34).
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`. The expectation is the finite sum over outcome vectors with weights `diskWeight J T b`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 18 (PDF p. 19), Eq. (33) and the identity before Eq. (34)

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_epoch_expected_cost (T J : ℕ) (hJ : diskStart J ≤ T) (k : ℕ) (hk : k < J) :
    ∑ b : Fin T → Bool, diskWeight J T b *
        diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) (k+1))) =
      (diskLen k : ℝ) * diskDelta k * ((1 - diskProb k) - (1 - diskProb k) ^ (diskLen k)) := by sorry
end MinimaxAltRegret.Main
