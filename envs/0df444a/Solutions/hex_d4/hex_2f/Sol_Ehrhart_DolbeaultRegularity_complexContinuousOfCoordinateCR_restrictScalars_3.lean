-- Prove2me | solution 3 for Ehrhart.DolbeaultRegularity.complexContinuousOfCoordinateCR_restrictScalars
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:10:30.86277+00:00
-- url     : https://prove2.me/submissions/c564f77f-b5a3-4f2b-90ef-b31e0c443e88

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.DolbeaultRegularity
open Set Function MeasureTheory Filter
open EqualitySaturatingKillingPaths
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution
theorem solution {n : ℕ}
    (D : TorusCharacters.LogSpace n →L[ℝ] ℂ)
    (hI : ∀ j : Fin n,
      D (Pi.single j Complex.I) =
        Complex.I • D (Pi.single j (1 : ℂ))) :
    (complexContinuousOfCoordinateCR D hI).restrictScalars ℝ = D := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold complexContinuousOfCoordinateCR; try unfold restrictScalars; first | fun_prop | continuity | measurability | simp_all | aesop)
