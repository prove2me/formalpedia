-- Prove2me | Theorems.hex_1b.hex_02.Thm_BN_l2Sphere_nonempty
-- name    : BN.l2Sphere_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:44.38278+00:00
-- url     : https://prove2.me/theorems/1b02d03d-5a08-4b14-a33f-d8942a1a55bc
-- title:
--   BN: l2 Sphere nonempty
-- statement:
--   The BN construction uses the l2 Sphere nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L47-L53
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L47-L53

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.l2Sphere_nonempty [Nonempty n] : (l2Sphere : Set (n → ℝ)).Nonempty := by sorry
