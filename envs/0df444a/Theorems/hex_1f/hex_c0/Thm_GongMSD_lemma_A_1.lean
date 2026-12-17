-- Prove2me | Theorems.hex_1f.hex_c0.Thm_GongMSD_lemma_A_1
-- name    : GongMSD.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:24.822396+00:00
-- url     : https://prove2.me/theorems/1fc06564-d40e-5cda-ab4a-7193d84316f8
-- title:
--   Lemma A.1 — mod-4 expansion of the cube of an $\mathbb F_4$ sum
-- statement:
--   For $a_1,\dots,a_m\in GF(4)$, reading the cubes and traces (elements of $\{0,1\}$) as integers, $(a_1\hat+\cdots\hat+a_m)^3\equiv\sum_ia_i^3+2\sum_{i<j}a_i^3a_j^3+\sum_{i<j}\mathrm{tr}(a_i^2a_j)+2\sum_{i<j<k}\mathrm{tr}(a_ia_ja_k)\pmod4$.
--
--   Differences from the source:
--   - encoding: $\{0,1\}$-valued cubes and traces summed in $\mathbb Z$ → lifted to $\mathbb Z_4$ (cube via `toBit`, trace via its $\mathbb Z_2$ value); reason: same values (App. A.2 convention)
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma A.1, p. 57

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Lemma A.1** (arXiv:2608.09727v1, p. 57). For `a_1, …, a_m ∈ GF(4)`, with cubes and traces
(elements of `{0, 1}`) read as integers,
`(a_1 + ⋯ + a_m)³ ≡ Σ_i a_i³ + 2 Σ_{i<j} a_i³a_j³ + Σ_{i<j} tr(a_i²a_j) + 2 Σ_{i<j<l} tr(a_ia_ja_l) (mod 4)`. -/
theorem lemma_A_1 (m : ℕ) (a : Fin m → BinField 2) :
    liftBit 4 (toBit ((∑ i, a i) ^ 3)) =
      ∑ i, liftBit 4 (toBit (a i ^ 3)) +
        2 * ∑ i, ∑ j, (if i < j then liftBit 4 (toBit (a i ^ 3)) * liftBit 4 (toBit (a j ^ 3)) else 0) +
        ∑ i, ∑ j, (if i < j then liftBit 4 (tr (a i ^ 2 * a j)) else 0) +
        2 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then liftBit 4 (tr (a i * a j * a l)) else 0) := by sorry

end GongMSD
