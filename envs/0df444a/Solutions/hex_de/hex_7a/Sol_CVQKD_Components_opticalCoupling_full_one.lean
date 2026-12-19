-- Prove2me | solution 1 for CVQKD.Components.opticalCoupling_full_one
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:55.59364+00:00
-- url     : https://prove2.me/submissions/2f57a87e-d971-4b82-b81a-8bc0542b4db8

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Literal one-copy honest amplitudes and ordinary complex volume.
These are coordinate equivalences on full spaces, not photon cutoffs. -/
open scoped BigOperators ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Purification

theorem solution (Λ : ParameterMatrix) (α ζ : Amplitudes (ABModes 1)) :
    opticalCoupling 1 Λ (fullAmplitude 1 α ζ) =
      Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) +
      Λ 0 1 * conj (α (0,0)) * conj (ζ (0,0)) +
      Λ 1 0 * conj (ζ (0,1)) * conj (α (0,1)) +
      Λ 1 1 * conj (ζ (0,1)) * conj (ζ (0,0)) := by
  simp only [opticalCoupling, Fin.sum_univ_one, Fin.sum_univ_two,
    fullAmplitude_inl_zero, fullAmplitude_inl_one, fullAmplitude_inr_zero,
    fullAmplitude_inr_one, add_assoc]
