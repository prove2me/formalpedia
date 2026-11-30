-- Prove2me | Theorems.hex_08.hex_85.Thm_MinimaxAltRegret_Main_disk_epoch_structure
-- name    : MinimaxAltRegret.Main.disk_epoch_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:30.038805+00:00
-- url     : https://prove2.me/theorems/08854feb-015f-4018-824e-a4c5b8790716
-- title:
--   Epoch bookkeeping of the multiscale disk construction
-- statement:
--   In the construction of Lemma B.1, epoch $j$ consists of $n_j=\lfloor 1/(2p_j)\rfloor$ active rounds followed by one zero-loss separator round, so the epochs start at $\tau_0=0$ and $\tau_j=\sum_{k<j}(n_k+1)$. This lemma records the bookkeeping facts:
--
--   1. $\tau_{k+1}=\tau_k+n_k+1$ for every $k$;
--   2. every round $\tau_k+i$ with $0\le i\le n_k$ (the $n_k$ active rounds and the separator of epoch $k$) belongs to epoch $k$, i.e. the largest $k'$ with $\tau_{k'}\le\tau_k+i$ is $k$;
--   3. every epoch has at least $n_k\ge4$ active rounds (since $p_k\le 1/9$).
--
--   These facts are used whenever losses of a given epoch are unfolded.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`. `diskEpochOf t` is the largest $k\le t$ with `diskStart k ≤ t`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 17 (PDF p. 18), Eq. (29) and the definition of the epochs I_j and separators

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_epoch_structure :
    (∀ k : ℕ, diskStart (k+1) = diskStart k + diskLen k + 1) ∧
    (∀ k i : ℕ, i ≤ diskLen k → diskEpochOf (diskStart k + i) = k) ∧
    (∀ k : ℕ, 4 ≤ diskLen k) := by sorry
end MinimaxAltRegret.Main
