-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcB.CaseZero.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:14.546324+00:00
-- url     : https://prove2.me/submissions/e4c661e7-1211-4315-b728-1da89fa13983

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_3d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerIntegrableQuadratic
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB GlobalTheory.CompanionTheory.WcB.CaseZero
namespace GlobalTheory.CompanionTheory.WcB.CaseZero
theorem _root_.solution {X Y a b δ M S P : ℝ} (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b)
    (hδ : δ = a * b) (hbM : b ≤ M) (hP0 : 0 ≤ P) (hPS : P ≤ S) :
    (X * Y * δ) ^ (1 / 2 : ℝ) * (Y * a)⁻¹ * P ≤ δ ^ (1 / 2 : ℝ) * δ⁻¹ * M * S * (X / Y) ^ (1 / 2 : ℝ) := by
  have hδ0 : 0 < δ := hδ ▸ mul_pos ha hb
  have hXY : 0 < X / Y := div_pos hX hY
  have e1 : (X * Y * δ) ^ (1 / 2 : ℝ) = (X / Y) ^ (1 / 2 : ℝ) * Y * δ ^ (1 / 2 : ℝ) := by
    have : X * Y * δ = (X / Y) * Y ^ 2 * δ := by field_simp
    rw [this, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hXY.le, Real.sqrt_sq hY.le]
  have e2 : a⁻¹ = b * δ⁻¹ := by rw [hδ]; field_simp
  have e3 : (X * Y * δ) ^ (1 / 2 : ℝ) * (Y * a)⁻¹ * P
      = δ ^ (1 / 2 : ℝ) * δ⁻¹ * b * P * (X / Y) ^ (1 / 2 : ℝ) := by
    rw [e1, mul_inv, e2]
    field_simp
  rw [e3]
  have h1 : 0 ≤ δ ^ (1 / 2 : ℝ) * δ⁻¹ := by positivity
  have h2 : 0 ≤ (X / Y) ^ (1 / 2 : ℝ) := by positivity
  have h3 : b * P ≤ M * S := mul_le_mul hbM hPS hP0 (hb.le.trans hbM)
  calc δ ^ (1 / 2 : ℝ) * δ⁻¹ * b * P * (X / Y) ^ (1 / 2 : ℝ)
      = δ ^ (1 / 2 : ℝ) * δ⁻¹ * (b * P) * (X / Y) ^ (1 / 2 : ℝ) := by ring
    _ ≤ δ ^ (1 / 2 : ℝ) * δ⁻¹ * (M * S) * (X / Y) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by ring
end GlobalTheory.CompanionTheory.WcB.CaseZero
