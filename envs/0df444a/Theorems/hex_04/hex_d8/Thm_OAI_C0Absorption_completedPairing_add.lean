-- Prove2me | Theorems.hex_04.hex_d8.Thm_OAI_C0Absorption_completedPairing_add
-- name    : OAI.C0Absorption.completedPairing_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T22:08:52.82702+00:00
-- url     : https://prove2.me/theorems/04d88e25-fa87-4f0c-b99a-f03e888cdf8a
-- title:
--   Additivity of extended test pairings
-- statement:
--   Let $Z$ be the completion of the molecules on a metric space $S$ under a selected norm, and let $f,g$ be bounded tests, i.e. $|\langle f,m\rangle|\le K\|m\|$ and similarly for $g$. Then for every $z\in Z$,
--   $$
--   \langle f+g,z\rangle=\langle f,z\rangle+\langle g,z\rangle .
--   $$
--
--   The extension of pairings from molecules to the completion is additive in the test function.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/C0Absorption/Duality.lean#L77-L91

import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality

open OAI OAI.C0Absorption
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
variable {S : Type*} [MetricSpace S] (L : ℕ → Set (S → ℝ)) (o : S)

theorem OAI.C0Absorption.completedPairing_add (f g : S → ℝ) (hf : BoundedTest L o f) (hg : BoundedTest L o g)
    (z : TestSpace L o) : completedPairing L o (fun s => f s+g s) z =
      completedPairing L o f z+completedPairing L o g z := by sorry
