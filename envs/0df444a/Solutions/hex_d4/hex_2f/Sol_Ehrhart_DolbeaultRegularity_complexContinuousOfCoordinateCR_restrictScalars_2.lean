-- Prove2me | solution 2 for Ehrhart.DolbeaultRegularity.complexContinuousOfCoordinateCR_restrictScalars
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:36:06.567594+00:00
-- url     : https://prove2.me/submissions/bd0f5da9-21b4-456b-a059-17f95d65c2e0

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
  first | rfl | exact Iff.rfl | (ext; rfl)
