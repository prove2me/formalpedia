-- Prove2me | solution 1 for CVQKD.Discrete.fiber_action
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:18.873195+00:00
-- url     : https://prove2.me/submissions/10781805-5e10-4b05-bbe3-235f85a27f82

import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open scoped TensorProduct

omit [CompleteSpace G] [CompleteSpace H] in
private theorem fiber_product (B : G →L[ℂ] H) (x : lp (fun _ : I => ℂ) 2) (y : G) :
    fiberMap I B (eveProduct x y) = eveProduct x (B y) := by
  apply lp.ext
  funext i
  rw [fiberMap_apply,eveProduct_apply,eveProduct_apply,map_smul]
end CVQKD.Discrete
end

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
open scoped TensorProduct

theorem solution (n : ℕ) (U : ModeUnitary n) (B : G →L[ℂ] H)
    (x : Joint n G) :
    fiberMap _ B (eveABAction n U x) = eveABAction n U (fiberMap _ B x) := by
  refine (eveTensor_denseRange (ι := Occupation (ABModes n)) (E := G)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp only [eveTensorLinear_tmul,eveABAction_product,fiber_product]
  | add v w hv hw => simp only [map_add,hv,hw]
