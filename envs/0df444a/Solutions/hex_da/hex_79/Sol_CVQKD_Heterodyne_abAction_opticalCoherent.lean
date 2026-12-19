-- Prove2me | solution 1 for CVQKD.Heterodyne.abAction_opticalCoherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:29.941781+00:00
-- url     : https://prove2.me/submissions/27d681a2-b9b2-464f-bd4e-b916facf3228

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_20.hex_b3.Thm_CVQKD_Heterodyne_secondQuantization_opticalCoherent

noncomputable section

/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    abAction n U (opticalCoherent (recordAmplitude n x y)) =
      opticalCoherent (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)) := by
  change secondQuantization (abUnitary n U) _ = _
  rw [secondQuantization_opticalCoherent, unitaryAmplitude_recordAmplitude]
