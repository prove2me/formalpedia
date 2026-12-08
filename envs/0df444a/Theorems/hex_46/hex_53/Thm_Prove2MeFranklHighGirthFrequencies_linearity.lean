-- Prove2me | Theorems.hex_46.hex_53.Thm_Prove2MeFranklHighGirthFrequencies_linearity
-- name    : Prove2MeFranklHighGirthFrequencies.linearity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:02.143833+00:00
-- url     : https://prove2.me/theorems/46539eeb-2dd8-571e-bb14-a8f7c548a6dc
-- title:
--   All points have frequency at least 657/1000
-- statement:
--   For k≥15, the same regularity and uniformity with pairwise generator intersections of size at most one imply every point belongs to at least 657/1000 of the unions. [Original source](https://arxiv.org/abs/2607.24414) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/frankl-generator-families/HIGH-GIRTH.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/docs/verification/frankl-components-44516856625/high-girth-theorem.json)
-- source:
--   Frankl’s conjecture, three-regular generator incidence subclasses, https://arxiv.org/abs/2607.24414

import Definitions.hex_d0.hex_82.Def_Prove2MeFranklHighGirthFrequencies

open Prove2MeFranklHighGirthFrequencies

open scoped BigOperators

theorem Prove2MeFranklHighGirthFrequencies.linearity {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 15 ≤ k)
    (F : Finset (Finset V)) (hU : ∀ B ∈ F, B.card=k) (hD : ThreeRegular F)
    (hL : ∀ B ∈ F, ∀ D ∈ F, B ≠ D → (B ∩ D).card ≤ 1) :
    ∀ x, 657*(Generated F).card ≤ 1000*frequency F x := by sorry
