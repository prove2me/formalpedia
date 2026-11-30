-- Prove2me | Theorems.hex_06.hex_b0.Thm_BN_euclInner_smul_right
-- name    : BN.euclInner_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:47:36.550145+00:00
-- url     : https://prove2.me/theorems/06b0c32c-5aa8-54cc-a300-d7b22ebed8df
-- title:
--   BN: eucl Inner smul right
-- statement:
--   The BN construction uses the eucl Inner smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L71-L73
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L71-L73

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.euclInner_smul_right (x y : EuclideanSpace ℝ n) (c : ℝ) :
    euclInner x (c • y) = c * euclInner x y := by sorry
