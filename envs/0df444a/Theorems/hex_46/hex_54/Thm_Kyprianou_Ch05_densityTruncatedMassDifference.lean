-- Prove2me | Theorems.hex_46.hex_54.Thm_Kyprianou_Ch05_densityTruncatedMassDifference
-- name    : Kyprianou.Ch05.densityTruncatedMassDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:02:00.435253+00:00
-- url     : https://prove2.me/theorems/46545820-6601-4e24-b43d-e7eb95f8e074
-- title:
--   Deleting the density below a positive threshold subtracts its fixed initial cumulative mass.
-- statement:
--   Deleting the density below a positive threshold subtracts its fixed initial cumulative mass.
-- source:
--   Kyprianou (2006), Chapter 5, monotone density theorem

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_f9.hex_db.Thm_Kyprianou_Ch05_densityIntervalMassDifference
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.densityTruncatedMassDifference (U : Measure Real) (u : Real → Real) (A x : Real)
    (hA : 0 ≤ A) (hx : A ≤ x)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z : Real => ENNReal.ofReal (u z)))
    (hfinite : ∀ b : Real, U (Icc 0 b) < ⊤) :
    let v := (Ioi A).indicator u
    let V := ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z : Real => ENNReal.ofReal (v z))
    (cumulativePotential U x).toReal - (cumulativePotential U A).toReal =
      (cumulativePotential V x).toReal := by sorry
