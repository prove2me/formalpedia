-- Prove2me | Theorems.hex_28.hex_7d.Thm_OAI_InternalCatalan_barrierCase2X_table_left_lt_B
-- name    : OAI.InternalCatalan.barrierCase2X_table_left_lt_B
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-07T19:01:00.351793+00:00
-- url     : https://prove2.me/theorems/287d587c-4979-4312-acd0-fb86c738c463
-- title:
--   OpenAI Catalan, Table 2 and Eq. (98) — X₂ < −0.98399 at the left ends of the last nine root brackets
-- statement:
--   Let $X_2$ be the case-$\kappa=2$ barrier function of the paper's Eq. (91) (`barrierCase2X`), built from the trial sequences $p,v$ of §7.1. For each $m$ among the nine integers $1531948062$, $2072448179$, $3208186484$, $4381119427$, $5851354199$, $7269030693$, $8390277402$, $9332614564$ and $9709786219$,
--
--   $$X_2\big(m/10^{10}\big)<-0.98399 .$$
--
--   These are rows ten to eighteen of Table 2 for $X_2$ (type B, the left end of a root bracket), with the cutoff $-.98399$ of Eq. (98). The values involve infinite series of logarithms of complex numbers; each bound is certified by rational arithmetic with explicit truncation errors (§7.3).
--
--   OpenAI, p. 41: “With the $10^{-8}$ allowance, the weaker cutoffs we shall actually use are” $-.98399$ for $X$ and $-1.60890$ for $Y$ in case $\kappa=2$ (Eq. (98)).
--
--   **Formalization note.** The split of the eighteen brackets into two groups of nine is not the paper's; it keeps each proof under the platform's size limit. Source: OpenAI, *Catalan's constant is irrational*, OpenAI Math Release, September 24, 2026, [github.com/openai/math](https://github.com/openai/math) (Apache License 2.0).
-- source:
--   OpenAI, Catalan's constant is irrational, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (paper: https://github.com/openai/math/blob/main/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf; Lean: lean/OAI/NumberTheory/Catalan, Apache License 2.0), p. 38-41, Table 2 and Eq. (98), κ = 2, function X, last nine root brackets

import Mathlib
import Definitions.hex_86.hex_78.Def_OAICatalanIrrationality

namespace OAI.InternalCatalan


theorem barrierCase2X_table_left_lt_B :
    ∀ m ∈ ([1531948062, 2072448179, 3208186484, 4381119427, 5851354199, 7269030693, 8390277402, 9332614564, 9709786219] : List ℤ),
      barrierCase2X (barrierBracketLeft m : ℝ) < (-98399 / 100000 : ℝ) := by
  sorry

end OAI.InternalCatalan
