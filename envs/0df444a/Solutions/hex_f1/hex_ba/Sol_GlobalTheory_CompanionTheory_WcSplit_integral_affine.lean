-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcSplit.integral_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:42.114666+00:00
-- url     : https://prove2.me/submissions/5b8683fa-b3f4-47d5-b678-d56478e8c3a3

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_f1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocal
import Theorems.hex_c8.hex_5c.Thm_GroundTheory_LocalField_integral_comp_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WcSplit
theorem _root_.solution (ν : Measure F) [ν.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) (b : F) (f : F → ℂ) :
    ∫ x, f (b + a * x) ∂ν = (((modulus a : ℝ)⁻¹ : ℝ) : ℂ) * ∫ x, f x ∂ν := by
  rw [integral_comp_mul_left ν ha (fun y => f (b + y)), integral_add_left_eq_self f b, Complex.real_smul]
end GlobalTheory.CompanionTheory.WcSplit
