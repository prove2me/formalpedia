-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.KeyApprox.map_inv_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:16:46.927176+00:00
-- url     : https://prove2.me/submissions/154869bf-326e-42e0-8d7b-7e209d1bbdf8

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_b4.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhoodStatement
import Definitions.hex_c4.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFiniteStatement
import Definitions.hex_48.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAllStatement
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDenseStatement
import Definitions.hex_b7.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionTraceOpenStatement
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSquareRootsNearOneStatement
import Definitions.hex_f2.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegralStatement
import Definitions.hex_cd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTraceStatement
import Definitions.hex_fd.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTraceStatement
import Definitions.hex_df.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugateStatement
import Definitions.hex_83.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnitsStatement
import Definitions.hex_ec.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.KeyApprox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.KeyApprox
theorem _root_.solution {A B : Type} [Ring A] [Ring B] (f : A →+* B) (Z : Aˣ) (z : Bˣ) (h : f Z = z) :
    f ((Z⁻¹ : Aˣ) : A) = ((z⁻¹ : Bˣ) : B) := by
  have h1 : f Z * f ((Z⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [h] at h1
  calc f ((Z⁻¹ : Aˣ) : A) = ((z⁻¹ : Bˣ) : B) * ((z : B) * f ((Z⁻¹ : Aˣ) : A)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((z⁻¹ : Bˣ) : B) := by rw [h1, mul_one]
end GlobalTheory.CompanionTheory.PlaneSA.KeyApprox
