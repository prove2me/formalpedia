-- Prove2me | Theorems.hex_2a.hex_f3.Thm_ShortPathDequant_lemma_5_4
-- name    : ShortPathDequant.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:44.581976+00:00
-- url     : https://prove2.me/theorems/2af3dd01-ac05-5fcb-9cb6-75e4cd7d5794
-- title:
--   Many light coordinates: $|L_{\mathrm{light}}|\ge n/2$
-- statement:
--   For every weighted MAX-$k$-CSP instance on $n$ variables, the set of light coordinates $L_{\mathrm{light}}=\{i:d_i\le2d_{\mathrm{avg}}\}$ satisfies
--   $$|L_{\mathrm{light}}|\ \ge\ \frac n2.$$
--
--   At least half the variables can be flipped cheaply. This keeps the restricted Hamming ball exponentially large.
--
--   Differences from the source: none.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.4, p. 26 (PDF 28)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.4** (Many light coordinates), arXiv:2604.12131v1, p. 26 (PDF 28):
for every weighted MAX-k-CSP instance on `n` variables, `|L_light| ≥ n/2`. -/
theorem lemma_5_4 {n k : ℕ} (I : WCSP n k) : (n : ℝ) / 2 ≤ I.light.card := by sorry

end ShortPathDequant
