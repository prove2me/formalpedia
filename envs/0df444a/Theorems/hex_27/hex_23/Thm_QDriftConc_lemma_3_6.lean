-- Prove2me | Theorems.hex_27.hex_23.Thm_QDriftConc_lemma_3_6
-- name    : QDriftConc.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:06.449181+00:00
-- url     : https://prove2.me/theorems/2723936a-e762-5bc8-91c5-74e9aea12456
-- title:
--   Lemma 3.6 — $\|A^N-B^N\|\le N\|A-B\|$ for contractions
-- statement:
--   Let $A,B$ be $d\times d$ complex matrices with operator norms $\|A\|\le1$ and $\|B\|\le1$. Then for every $N\in\mathbb N$
--   $$\|A^N-B^N\|\le N\,\|A-B\| .$$
--   In the paper $A=\mathbb EV$ (the mean of one qDRIFT step) and $B=U^{1/N}=e^{-i(t/N)H}$.
--
--   Differences from the source:
--   - generalization: the matrices EV and U^{1/N} with ‖EV‖ ≤ 1, ‖U^{1/N}‖ ≤ 1 → any A, B with ‖A‖ ≤ 1, ‖B‖ ≤ 1, every N ∈ ℕ; reason: the proof uses only the two norm bounds; EV and U^{1/N} are instances
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.6 (p. 18)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.6** (p. 18). For square complex matrices `A, B` with `‖A‖ ≤ 1` and `‖B‖ ≤ 1`
(operator norm; in the paper `A = EV`, `B = U^{1/N}`) and every `N`,
`‖A^N − B^N‖ ≤ N ‖A − B‖`. -/
theorem lemma_3_6 {d : ℕ} (A B : Op d) (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) (N : ℕ) :
    opNorm (A ^ N - B ^ N) ≤ N * opNorm (A - B) := by sorry

end QDriftConc
