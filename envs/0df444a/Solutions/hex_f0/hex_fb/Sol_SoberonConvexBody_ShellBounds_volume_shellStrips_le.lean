-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.volume_shellStrips_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:38.289786+00:00
-- url     : https://prove2.me/submissions/b7f4d4a1-85bb-433e-88fd-81c9e1e233e5

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_83.hex_95.Thm_SoberonConvexBody_ShellBounds_volume_shellStrips
import Theorems.hex_04.hex_3e.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_frameStrips_le


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (h : Real) (hh : 0 ≤ h) :
    volume (shellStrips a b q h) ≤ ENNReal.ofReal (64 * h * (b-a)) := by
  rw [volume_shellStrips a b ha hab q h]
  calc
    sphereVolume (frameStrips q h) * ENNReal.ofReal ((b-a)/4)
        ≤ ENNReal.ofReal (256*h) * ENNReal.ofReal ((b-a)/4) := by
      gcongr
      exact sphereVolume_frameStrips_le q hq h hh
    _ = ENNReal.ofReal (64*h*(b-a)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 256*h)]
      congr 1
      ring
end SoberonConvexBody.ShellBounds
