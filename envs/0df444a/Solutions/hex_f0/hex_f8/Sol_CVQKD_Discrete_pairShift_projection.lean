-- Prove2me | solution 1 for CVQKD.Discrete.pairShift_projection
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:08.904633+00:00
-- url     : https://prove2.me/submissions/df7a496c-6813-4c5a-816a-ca6a42607a3f

import Definitions.hex_8e.hex_99.Def_CVQKD_Discrete_Radial_Damping
import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Theorems.hex_3c.hex_00.Thm_CVQKD_Discrete_dampedRaise_injective
import Theorems.hex_2d.hex_4f.Thm_CVQKD_Discrete_dampedRaise_intertwines
import Theorems.hex_f4.hex_70.Thm_CVQKD_Discrete_photon_adjoint
import Theorems.hex_3d.hex_6a.Thm_CVQKD_Discrete_polarShift_intertwines
import Theorems.hex_ae.hex_18.Thm_CVQKD_Discrete_raisedGrade_in
import Theorems.hex_ab.hex_63.Thm_CVQKD_Discrete_raisedGrade_out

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
variable {n : ℕ} (hn : 0 < n)
include hn

theorem solution (P : ℕ → Prop) :
    pairShift n ∘L photons (ABModes n) (fun q => P (q+2)) =
      photons (ABModes n) P ∘L pairShift n := by
  have he : dampedRaise n ∘L photons (ABModes n) (fun q => P (q+2)) =
      photons (ABModes n) P ∘L dampedRaise n := by
    apply dampedRaise_intertwines
    intro q x
    rw [raisedGrade_in,raisedGrade_out]
  exact polarShift_intertwines _ (dampedRaise_injective n hn) _ _ he
    (by rw [photon_adjoint, photon_adjoint]; exact he)
