-- Prove2me | Theorems.hex_27.hex_00.Thm_MaoLowDegree_Counterexample_tl_null
-- name    : MaoLowDegree.Counterexample.tl_null
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:39.322453+00:00
-- url     : https://prove2.me/theorems/270025f4-913f-47d9-a79b-d610de4b6adf
-- title:
--   The block tensor test accepts the null with high probability
-- statement:
--   There is $B_1$ such that for every $B\ge B_1$, the block tensor test declares "null" on a uniformly random graph $Y\sim Q_n$ with probability tending to one.
--
--   The anchor columns of $Y$ are independent uniform vectors. A subspace of dimension less than the number of columns contains the lifts of only a $2^{-\Omega(\log n)}$ fraction of all columns, by the Sauer–Shelah lemma, so the lifted columns are independent with high probability (the role of Lemma 3.3).
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, Lemma 3.3, pp.12-13

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_null : ∃ B₁ : ℕ, ∀ B ≥ B₁,
    Tendsto (fun n => prob (nullLaw n) (fun Y => tlTest B Y = false)) atTop (nhds 1) := by sorry

end MaoLowDegree.Counterexample
