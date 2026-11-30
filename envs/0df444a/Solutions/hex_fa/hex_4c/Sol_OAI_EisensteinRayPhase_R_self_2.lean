-- Prove2me | solution 2 for OAI.EisensteinRayPhase.R_self
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T23:06:52.81251+00:00
-- url     : https://prove2.me/submissions/309714ee-4257-41c0-976b-5784c1a3ab4d

import Definitions.hex_3c.hex_d4.Def_OAI_NumberTheory_DirichletL_ChineseRemainder_AdditiveCharacters
import Definitions.hex_af.hex_13.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinIdeals
import Definitions.hex_16.hex_23.Def_OAI_NumberTheory_DirichletL_Cusp_MatrixPhases
set_option autoImplicit false
open OAI
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
noncomputable section
open OAI.EisensteinRayPhase

theorem solution (a : SquareClass) : R a a = (-1) ^ (a.2.val) := by
  decide +revert
