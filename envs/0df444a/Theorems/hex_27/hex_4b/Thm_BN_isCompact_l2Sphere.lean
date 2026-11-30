-- Prove2me | Theorems.hex_27.hex_4b.Thm_BN_isCompact_l2Sphere
-- name    : BN.isCompact_l2Sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:51:47.351714+00:00
-- url     : https://prove2.me/theorems/274b4d2b-ce67-521e-a501-1e21d6a8a30d
-- title:
--   BN: is Compact l2 Sphere
-- statement:
--   The BN construction uses the is Compact l2 Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L33-L45
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L33-L45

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

theorem BN.isCompact_l2Sphere : IsCompact (l2Sphere : Set (n → ℝ)) := by sorry
