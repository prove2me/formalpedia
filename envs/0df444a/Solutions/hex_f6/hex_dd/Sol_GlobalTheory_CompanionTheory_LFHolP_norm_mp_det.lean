-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFHolP.norm_mp_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T16:01:03.827253+00:00
-- url     : https://prove2.me/submissions/8f1f5071-9c42-4c89-aa46-3af0683ec085

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
import Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedShellFormula
import Definitions.hex_b3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBound
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Definitions.hex_6d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableZFOfBound
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFHolP
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (k : GL (Fin 2) F) (z : ℂ) : ‖mp (GeneralLinearGroup.det k) z‖ = dk k ^ z.re := by 
  have hd_ne : modulus ((GeneralLinearGroup.det k : Fˣ) : F) ≠ 0 := fun h0 => by
    have h1 : modulus ((GeneralLinearGroup.det k : Fˣ) : F) * modulus ((GeneralLinearGroup.det k : Fˣ) : F)⁻¹ = 1 := by
      rw [← modulus_mul, mul_inv_cancel₀ (GeneralLinearGroup.det k).ne_zero, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hd_pos : (0 : ℝ) < (modulus ((GeneralLinearGroup.det k : Fˣ) : F) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd_ne)
  simpa [mp, dk] using Complex.norm_cpow_eq_rpow_re_of_pos hd_pos z
