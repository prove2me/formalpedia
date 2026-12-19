-- Prove2me | solution 1 for CVQKD.Discrete.integrated_frame
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:30.92866+00:00
-- url     : https://prove2.me/submissions/74d085e0-fc7e-4987-8553-f1972073568a

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_9a.hex_40.Thm_CVQKD_Discrete_frame_mass
import Theorems.hex_4e.hex_b8.Thm_CVQKD_Discrete_split_mass
import Theorems.hex_a7.hex_bd.Thm_CVQKD_Discrete_sum_lower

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

theorem solution (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) (A : Outcome n → Space (Fin n) →L[ℂ] H)
    (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∫⁻ y, ∑' i, mass (A y (d i)) := by
  let f (j : J) (r : Words n m) (y : Outcome n) :=
    mass (W j (A y (star (secondQuantizationEquiv (U j) (aliceSample L r)))))
  have he (j : J) (r : Words n m) :
      (∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) = ∫⁻ y, f j r y :=
    (outcomeAction_measurePreserving n (U j)).lintegral_comp_emb
      (outcomeAction n (U j)).toHomeomorph.measurableEmbedding (f j r)
  simp_rw [he]
  refine le_trans (Finset.sum_le_sum (fun j _ => sum_lower (f j))) ?_
  refine le_trans (sum_lower (fun j y => ∑ r, f j r y)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  refine le_trans (Finset.sum_le_sum fun j _ =>
    frame_mass d L (secondQuantizationEquiv (U j)) ((W j).comp (A y))) ?_
  rw [← Finset.mul_sum]
  exact le_of_eq (congrArg (ENNReal.ofReal ((‖L‖^2)^n) * ·)
    (split_mass (fun i => A y (d i)) W hw))
