-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertTorus.sqrtQ_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:38.98008+00:00
-- url     : https://prove2.me/submissions/75dff247-6b29-4854-9077-46f6fc6bec86

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_a1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuation
import Theorems.hex_99.hex_4b.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_modulus_unif_zpow
import Theorems.hex_8f.hex_e0.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_cpow_half_sq
import Theorems.hex_c8.hex_90.Thm_GlobalTheory_CompanionTheory_LFCoords_modulus_unif_zpow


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
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertTorus
open GlobalTheory.CompanionTheory.NormGauss
namespace GlobalTheory.CompanionTheory.SphTheta.InertTorus
theorem _root_.solution (k : ℤ) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    (((modulus ((GLnLocal.uniformizer F : F) ^ k) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      Spherical.sqrtQ F ^ (-k) := by
  rw [modulus_unif_zpow, cpow_half_sq (zpow_nonneg (NNReal.coe_nonneg _) _),
    Complex.ofReal_zpow]
  rfl
end GlobalTheory.CompanionTheory.SphTheta.InertTorus
