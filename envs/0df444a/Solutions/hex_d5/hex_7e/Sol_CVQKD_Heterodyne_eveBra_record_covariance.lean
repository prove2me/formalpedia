-- Prove2me | solution 1 for CVQKD.Heterodyne.eveBra_record_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:20.624804+00:00
-- url     : https://prove2.me/submissions/3bbf281b-0fac-421b-91a4-db64f00aff15

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_da.hex_79.Thm_CVQKD_Heterodyne_abAction_opticalCoherent
import Theorems.hex_54.hex_ed.Thm_CVQKD_Heterodyne_eveBra_covariance

noncomputable section

/-! Actual optical ket insertion and retained-Eve bra in completed occupation
coordinates. The maps act on the entire Hilbert tensor representation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
variable {M E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    (eveBra (E := E) (opticalCoherent
      (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)))).comp
        (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra (opticalCoherent (recordAmplitude n x y)) := by
  rw [← abAction_opticalCoherent]
  exact eveBra_covariance n U _
