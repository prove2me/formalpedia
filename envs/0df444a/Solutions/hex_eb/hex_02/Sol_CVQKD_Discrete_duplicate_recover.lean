-- Prove2me | solution 1 for CVQKD.Discrete.duplicate_recover
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:25.866839+00:00
-- url     : https://prove2.me/submissions/4c58c984-3327-40d6-8606-9a90c3ea88cc

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_f4.hex_cb.Thm_CVQKD_Discrete_fiber_supported
import Theorems.hex_ca.hex_ec.Thm_CVQKD_Discrete_pairShift_isometry
import Theorems.hex_fe.hex_ec.Thm_CVQKD_Discrete_shift_nilpotent

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution (hn : 0 < n) {K : ℕ} (v : PhysicalSpace n)
    (hw : copyPhotonCutoff n K v = v) (m : ℕ) :
    (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a v))) =
      physicalEveEquiv n v := by
  let S := fiberMap (Occupation (ABModes n)) (pairShift n)
  have hs := fiber_isometry (Occupation (ABModes n)) _ (pairShift_isometry hn)
  have hz : ((adjoint S)^(K+1)) (physicalEveEquiv n v) = 0 := by
    apply lp.ext
    funext d
    unfold S
    rw [fiber_adjoint, fiber_power,
      shift_nilpotent hn K _ (fiber_supported v hw d)]
    rfl
  have he := radial_sum S (K+1) (physicalEveEquiv n v) hz
  simp only [duplicate_map,copyUnit,← fiber_unit, matrixUnit_back _ hs]
  exact he
