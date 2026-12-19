-- Prove2me | solution 1 for CVQKD.Discrete.duplicate_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:42.94657+00:00
-- url     : https://prove2.me/submissions/3fbaa560-3135-46c8-86f0-3cd46af1b24a

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_ca.hex_ec.Thm_CVQKD_Discrete_pairShift_isometry
import Theorems.hex_8b.hex_f7.Thm_CVQKD_Discrete_unit_total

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

theorem solution (hn : 0 < n) (K m : ℕ) (v : PhysicalSpace n) :
    (∑ a : Fin (K+1), ‖duplicate n m a v‖^2) ≤ ‖v‖^2 := by
  have he := unit_total _ (fiber_isometry (Occupation (ABModes n)) _ (pairShift_isometry hn))
    (K+1) m (physicalEveEquiv n v)
  simp only [fiber_unit,LinearIsometryEquiv.norm_map] at he
  simp only [duplicate,LinearIsometryEquiv.norm_map,copyUnit]
  exact he
