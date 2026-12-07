-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.mp_uniformizer_zpow_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:59.459102+00:00
-- url     : https://prove2.me/submissions/25e5accc-4c9a-406f-a44f-5a3ea3108b56

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfUniformizerPower
import Theorems.hex_07.hex_f1.Thm_GroundTheory_Automorphic_Measures_modulus_units
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
namespace GlobalTheory.CompanionTheory.WS
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (m : ℤ) :
    mp (Iwasawa.uniformizerUnit F ^ m) (1 / 2) = Spherical.sqrtQ F ^ (-m) := by
  set r : NNReal := NNReal.sqrt (Spherical.qF F : NNReal) with hr
  have hr2 : r ^ 2 = (Spherical.qF F : NNReal) := NNReal.sq_sqrt _
  have hmod : Measures.modulus (((Iwasawa.uniformizerUnit F ^ m : Fˣ)) : F) = (r ^ (-m)) ^ 2 := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Iwasawa.coe_uniformizerUnit,
      Spherical.modulus_uniformizer, ← hr2, ← zpow_natCast r 2, ← zpow_natCast (r ^ (-m)) 2,
      ← _root_.zpow_neg, ← _root_.zpow_mul, ← _root_.zpow_mul]
    congr 1
    push_cast
    ring
  have hS : Spherical.sqrtQ F = ((r : ℝ) : ℂ) := rfl
  have ht : (0 : ℝ) ≤ ((r ^ (-m) : NNReal) : ℝ) := NNReal.coe_nonneg _
  have hbr : GroundTheory.LocalField.modulus (((Iwasawa.uniformizerUnit F ^ m : Fˣ)) : F) = (r ^ (-m)) ^ 2 := by
    rw [← GroundTheory.LocalField.distribHaarChar_eq_modulus, ← Measures.modulus_units, hmod]
  unfold mp
  rw [hbr, hS, NNReal.coe_pow, Complex.ofReal_pow]
  have h1 : (((r ^ (-m) : NNReal) : ℝ) : ℂ) ^ 2 = (((((r ^ (-m) : NNReal) : ℝ) ^ 2 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [h1]
  have h2 : ((1 : ℂ) / 2) = (((1 / 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq ht,
    NNReal.coe_zpow, Complex.ofReal_zpow]
end GlobalTheory.CompanionTheory.WS
