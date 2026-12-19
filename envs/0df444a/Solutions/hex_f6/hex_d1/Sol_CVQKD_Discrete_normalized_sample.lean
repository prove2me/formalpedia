-- Prove2me | solution 1 for CVQKD.Discrete.normalized_sample
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:09.243625+00:00
-- url     : https://prove2.me/submissions/0d76fa16-3ff8-4747-a675-0546cc860c90

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_af.hex_3d.Thm_CVQKD_Components_finiteCopyBobVector_aliceBra
import Theorems.hex_49.hex_f8.Thm_CVQKD_Discrete_aliceTuple_coherent
import Theorems.hex_cf.hex_2f.Thm_CVQKD_Discrete_amplitude_star
import Theorems.hex_61.hex_05.Thm_CVQKD_Discrete_packRows_coherent
import Theorems.hex_da.hex_79.Thm_CVQKD_Heterodyne_abAction_opticalCoherent
import Theorems.hex_20.hex_b3.Thm_CVQKD_Heterodyne_secondQuantization_opticalCoherent

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

open CVQKD.Invariant
variable {n m : ℕ}

private theorem tuple_total (v w : TupleSpace n)
    (h : ∀ x : Outcome n, inner ℂ (tupleCoherent (WithLp.ofLp x)) v =
      inner ℂ (tupleCoherent (WithLp.ofLp x)) w) : v = w := by
  let U := occupationReindex (outcomeOccupationCopies n)
  apply U.injective
  apply eq_of_optical_inner_eq
  intro x
  rw [← aliceTuple_coherent]
  exact ((U.inner_map_map _ v).trans (h x)).trans (U.inner_map_map _ w).symm

/-- Extending the simultaneous rotation identity in Alice's bra gives
the unfiltered field for any actual discrete row and every Bob record. -/
private theorem rotated_sample (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix)
    (U : ModeUnitary n) (r : Words n m) (y : Outcome n) :
    sampleVector L U (componentVector n Λ) r y =
      eveBra (secondQuantizationEquiv U (aliceSample L r))
        (finiteCopyBobVector n Λ (outcomeAction n U y)) := by
  let F := (abAction n U).toLinearIsometry.toContinuousLinearMap.comp (packRows y)
  let G := (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap.comp (aliceTuple n)
  let p := componentVector n Λ
  let w := finiteCopyBobVector n Λ (outcomeAction n U y)
  apply ext_inner_left ℂ
  intro u
  have he : adjoint F (eveCoordinate u p) = adjoint G (eveCoordinate u w) := by
    apply tuple_total
    intro x
    rw [adjoint_inner_right,adjoint_inner_right,← inner_eveBra,← inner_eveBra]
    change inner ℂ u (eveBra (abAction n U (packRows y (tupleCoherent (WithLp.ofLp x)))) p) =
      inner ℂ u (eveBra (secondQuantization U
        (aliceTuple n (tupleCoherent (WithLp.ofLp x)))) w)
    rw [packRows_coherent,abAction_opticalCoherent,aliceTuple_coherent,
      secondQuantization_opticalCoherent]
    exact congrArg (fun z => inner ℂ u z)
      (finiteCopyBobVector_aliceBra n Λ (outcomeAction n U x) (outcomeAction n U y)).symm
  change inner ℂ u (eveBra (F (tupleSample L r)) p) =
    inner ℂ u (eveBra (G (tupleSample L r)) w)
  rw [inner_eveBra,inner_eveBra,← adjoint_inner_right F,← adjoint_inner_right G,he]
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
open CVQKD.Invariant
variable {n m : ℕ}

theorem solution (L : Levels m →L[ℂ] Levels m) (Λ : ParameterMatrix)
    (U : ModeUnitary n) (r : Words n m) (y : Outcome n) :
    bobAmplitude n Λ (outcomeAction n U y) (star (secondQuantizationEquiv U (aliceSample L r))) =
      ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) •
        sampleVector L U (componentVector n Λ) r y := by
  rw [bobAmplitude,amplitude_star,normalizedFiniteCopyBobVector,map_smul,rotated_sample]
  simp only [gaussianDensity,(outcomeAction n U).norm_map]
