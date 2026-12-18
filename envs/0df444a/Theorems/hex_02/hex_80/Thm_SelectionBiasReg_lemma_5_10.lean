-- Prove2me | Theorems.hex_02.hex_80.Thm_SelectionBiasReg_lemma_5_10
-- name    : SelectionBiasReg.lemma_5_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:06.35348+00:00
-- url     : https://prove2.me/theorems/0280fd83-911a-5175-b847-b27083ad35c0
-- title:
--   Lemma 5.10 — the survival-set truncation classes satisfy Condition 1
-- statement:
--   The Cartesian product of the classes $(F_T,S_T,D_T,Q_T)$ of Example 5.8 satisfies Condition 1.
--
--   Differences from the source:
--   - encoding: $\mathcal X=\{0,1\}\subset\mathbb R$; sections $S\cap(\{x\}\times\mathbb R)$ open → the subtype $\{0,1\}$; the section $\{y:(x,y)\in S\}$ open in $\mathbb R$; reason: openness relative to the line, as the example intends
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 5.10, p. 33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 5.10** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma 5.10, p. 33).
The concept classes `(F_T, S_T, D_T, Q_T)` of Example 5.8 satisfy Condition 1 (for their
Cartesian product, the Section 5 convention). -/
theorem lemma_5_10 :
    Condition1 (cartesian truncF truncS truncD truncQ) := by sorry

end SelectionBiasReg
