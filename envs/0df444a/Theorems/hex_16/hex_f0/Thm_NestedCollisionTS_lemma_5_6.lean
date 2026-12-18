-- Prove2me | Theorems.hex_16.hex_f0.Thm_NestedCollisionTS_lemma_5_6
-- name    : NestedCollisionTS.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:14.880148+00:00
-- url     : https://prove2.me/theorems/16f0dea4-5f14-5e77-88f0-eb1db3ed251f
-- title:
--   Lemma 5.6 — label-collision success ≤ (√(20T²V/N₀) + √(2/N₀))² (corrected: explicit bound of the proof in place of O(T²V/N₀))
-- statement:
--   **Lemma 5.6** (arXiv:2602.23763v3, p. 23). Fix a label function $\mathsf{Lbl}:[M]\to[N]$ and a target label $y^*$. Let $\mathcal A$ make $T$ queries to a random oracle $G:[M]\to[N_0]$ (phase queries, $N_0=2^{n_0}$) and try to output a pair of label-$y^*$ collisions. Let $V$ be as in Definition 5.3, for the run of $\mathcal A$ with $\mathsf{CPhO}$ from the empty database. Then
--   $$\Pr[\mathcal A\text{ wins}]\le\Big(\sqrt{20T^2V/N_0}+\sqrt{2/N_0}\Big)^2,$$
--   and the bound does not depend on $\mathsf{Lbl}$.
--
--   Differences from the source:
--   - correction: success probability O(T²V/N₀) (p. 23) → success probability ≤ (√(20T²V/N₀) + √(2/N₀))², the last line of the proof (equations (6)-(9), pp. 24-26); reason: the printed bound fails at V = 0: an algorithm that outputs a fixed label-y* pair (x, x′), x ≠ x′, without querying has V = 0 and wins with probability 1/N₀ > 0; the corrected bound is O(T²V/N₀) whenever T²V ≥ 1
--   - generalization: initial state |0⟩ of XUWR → any initial unit vector; reason: contains the paper's case
--   - encoding: "success probability" of 𝒜 with the random oracle G → average over uniform G of the probability that the decoded output (x, x′) of R has x ≠ x′, Lbl x = Lbl x′ = y*, G x = G x′, with phase queries PhO_G; reason: the setting of Lemma 4.6 used in the proof (6)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 5.6, p. 23

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 5.6** (arXiv:2602.23763v3, p. 23; corrected: the explicit bound of the proof, (6)-(9),
pp. 24-26, in place of `O(T²V/N₀)`). For any fixed label function `Lbl : [M] → [N]`, let `𝒜` be a
quantum algorithm making `T` queries to the oracle `G : [M] → [N₀]`, `N₀ = 2^{n₀}`, whose goal is
to find a pair of label-`y*` collisions. Define `V` according to Definition 5.3 (the run of `𝒜`
with the compressed phase oracle). Then its success probability (with a random oracle `G`
queried by phase queries) is at most `(√(20 T² V / N₀) + √(2 / N₀))²`.

The printed `O(T² V / N₀)` fails at `V = 0` (an algorithm that outputs a fixed label-`y*` pair
without querying wins with probability `1/N₀ > 0`); the bound stated here is the last line of
the proof, which is `O(T² V / N₀)` when `T² V ≥ 1`. The constant does not depend on `Lbl`. -/
theorem lemma_5_6 {M N n0 T : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] (Lbl : Fin M → Fin N) (ystar : Fin N) (A : UAlg (Fin M) W R n0 T)
    (out : R → Fin M × Fin M) :
    lblCollSuccess A Lbl ystar out ≤
      (Real.sqrt (20 * (T : ℝ) ^ 2 * avgLoad A Lbl ystar / 2 ^ n0) +
        Real.sqrt (2 / 2 ^ n0)) ^ 2 := by sorry

end NestedCollisionTS
