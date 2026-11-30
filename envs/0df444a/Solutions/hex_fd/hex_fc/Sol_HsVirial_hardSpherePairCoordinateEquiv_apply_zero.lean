-- Prove2me | solution 1 for HsVirial.hardSpherePairCoordinateEquiv_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:09.860755+00:00
-- url     : https://prove2.me/submissions/f54568d2-53da-41f9-9e74-81a408d3d599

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
namespace HsVirial
theorem _root_.solution
    (p : HSPosition 3 × HSPosition 3) (a : Fin 3) :
    hardSpherePairCoordinateEquiv p (0, a) = p.1.ofLp a := by
  rcases p with ⟨p, q⟩
  rfl
end HsVirial
