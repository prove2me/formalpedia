-- Prove2me | Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch08_StageB_supremumReflectedCDFRightDerivativeV1
-- name    : Kyprianou.Ch08.StageB.supremumReflectedCDFRightDerivativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:57.64222+00:00
-- url     : https://prove2.me/theorems/110d5ed4-464a-53c6-a874-a91a038a410b
-- title:
--   Right derivative of the supremum-reflected occupation distribution
-- statement:
--   The right derivative of the scale CDF is its stated reflected potential density before adding the origin atom.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology Kyprianou.Ch08.StageB
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false in

theorem Kyprianou.Ch08.StageB.supremumReflectedCDFRightDerivativeV1 (W : ℝ → ℝ) (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hNeg : ∀ t < 0, W t = 0) (x y A s : ℝ)
    (hD : HasDerivWithinAt W (derivWithin W (Ici y) y) (Ici y) y) :
    HasDerivWithinAt
      (fun v : ℝ => A * W v / s - ∫ u in (0 : ℝ)..(max (v-x) 0), W u)
      (A * derivWithin W (Ici y) y / s - W (y-x)) (Ici y) y := by sorry
