-- Prove2me | Theorems.hex_1e.hex_ab.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_TestN_mem_intH_iff
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.mem_intH_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:26:44.894165+00:00
-- url     : https://prove2.me/theorems/1eabef2a-e0c1-5806-98f9-5664071e8f52
-- title:
--   Test N: mem int H iff
-- statement:
--   The Test N construction uses the mem int H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L233-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L233-L243

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_f5.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HCoContinuousAddEquivStatement
import Definitions.hex_ff.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesNaturalInRingStatement
import Definitions.hex_0f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPairingInCoordinatesStatement
import Definitions.hex_49.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinateFormSymmetricNondegenerateStatement
import Definitions.hex_7c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesMeasurePreservingStatement
import Definitions.hex_ae.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneInvariantUnderMatrixStatement
import Definitions.hex_1a.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionContinuousCompactSupportAltBis
import Definitions.hex_59.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixPreservesIntegersAlmostAllStatement
import Definitions.hex_01.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierInversionInvariantMatrixStatement
import Definitions.hex_0d.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityProductBumpsStatement
import Definitions.hex_1b.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductNeighbourhoodsShrinkCompactOpenStatement
import Definitions.hex_a4.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureEulerProduct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef (testT fouA intF boxA)

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.mem_intH_iff {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {d : ℕ}
    (b : Module.Basis (Fin d) F E) {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HermR (AF F) σ n) :
    hermFin σ y ∈ intH σ b n S ↔ ∀ i, sndA F (hCo (AF F) σ b y i) ∈ intF S := by sorry
