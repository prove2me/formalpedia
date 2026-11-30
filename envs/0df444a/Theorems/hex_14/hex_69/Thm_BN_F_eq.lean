-- Prove2me | Theorems.hex_14.hex_69.Thm_BN_F_eq
-- name    : BN.F_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:26:15.591054+00:00
-- url     : https://prove2.me/theorems/14697a1f-70c9-501c-9a3d-8f6c7d641333
-- title:
--   BN: F eq
-- statement:
--   The BN construction uses the F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L55-L60
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L55-L60

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.F_eq (hA : A.IsHermitian) [Nontrivial n] :
    F hA = (max (lambdaMax hA) 0) ^ 2 + (max (lambdaSecond hA) 0) ^ 2 := by sorry
