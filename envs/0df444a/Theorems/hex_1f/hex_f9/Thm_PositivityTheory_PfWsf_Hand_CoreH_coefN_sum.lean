-- Prove2me | Theorems.hex_1f.hex_f9.Thm_PositivityTheory_PfWsf_Hand_CoreH_coefN_sum
-- name    : PositivityTheory.PfWsf.Hand.CoreH.coefN_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:30:52.400483+00:00
-- url     : https://prove2.me/theorems/1ff9d65f-c945-53bd-9a6e-07879d8db6ab
-- title:
--   Core H: coef N sum
-- statement:
--   The Core H construction uses the coef N sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/HermitianIntegrability/PureIdentity.lean#L288-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/HermitianIntegrability/PureIdentity.lean#L288-L309

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_cf.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfRankSmallOrZeroStatement
import Definitions.hex_35.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSchwartzFunctionIntegrableStatement
import Definitions.hex_d8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureEventuallyStandardStatement
import Definitions.hex_69.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecompositionStatement
import Definitions.hex_3c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelicStatement
import Definitions.hex_fc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinUnfoldingIdentityStatement
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilIntegralNormalisedStatement
import Definitions.hex_69.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureEulerProductStatement
import Definitions.hex_06.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreMeasureUnramifiedStatement
import Definitions.hex_dd.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreMeasureStandardVolumeStatement
import Definitions.hex_b3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureExistsStatement
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormulaStatement
import Definitions.hex_6c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMatrixIntegralAlmostAllPlacesStatement
import Definitions.hex_c1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatFiniteSumOfProductsStatement
import Definitions.hex_bd.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSchwartzOrbitalIntegralStatement
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFourierCharacterOfMatrixStatement
import Definitions.hex_15.hex_c0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_PureIdentity
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
open PositivityTheory PositivityTheory.PfWsf PositivityTheory.PfWsf.Hand PositivityTheory.PfWsf.Hand.CoreH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.PfWsf.Hand.CoreH.coefN_sum (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    {n : ℕ} (h2n : 2 * n < M) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ)
    (dx : Measure (Fin n → Fin M → AF F ⊗[F] E)) (hdx : SdW F E σ M J (AF F) ψ n dx)
    (db : Measure (HermR (AF F) σ n)) (hdb : SdHerm F E σ (AF F) ψ n db)
    (hInt : ∀ Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ → Integrable (GlobalTheory.CompanionTheory.SiegelND.starN σ J ψ dx Φ) db)
    (T : Matrix (Fin n) (Fin n) E) (N : ℕ) (Φ : Fin N → (Fin n → Fin M → AF F ⊗[F] E) → ℂ)
    (hΦ : ∀ i, IsSchwartzBruhat (Φ i)) :
    GlobalTheory.CompanionTheory.SiegelND.coefN σ J ψ dx db (fun X => ∑ i, Φ i X) T = ∑ i, GlobalTheory.CompanionTheory.SiegelND.coefN σ J ψ dx db (Φ i) T := by sorry
