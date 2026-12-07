-- Prove2me | solution 2 for HsVirial.hardSpherePairCoordinateEquiv_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:45:27.807374+00:00
-- url     : https://prove2.me/submissions/ed614499-63ac-4aaa-ab9f-7fc7f207ba17

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution
    (p : HSPosition 3 × HSPosition 3) (a : Fin 3) :
    hardSpherePairCoordinateEquiv p (0, a) = p.1.ofLp a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
