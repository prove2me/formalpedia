-- Prove2me | Theorems.hex_06.hex_1b.Thm_GlobalTheory_CompanionTheory_SW_ThW_core
-- name    : GlobalTheory.CompanionTheory.SW.ThW.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:15:24.605818+00:00
-- url     : https://prove2.me/theorems/061bfc82-f972-59de-a6a8-eb347b1cfb9c
-- title:
--   Th W: core
-- statement:
--   The Th W construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaFunctionAutomorphy.lean#L236-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaFunctionAutomorphy.lean#L236-L283

import Mathlib
import Definitions.hex_f7.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SumRhoEqTrace
import Definitions.hex_2e.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatumStatement
import Definitions.hex_7b.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOrthogonalGroupInvarianceStatement
import Definitions.hex_98.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierInversionSchwartzBruhatStatement
import Definitions.hex_dd.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierTransformLatticeIndicatorStatement
import Definitions.hex_09.hex_b9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PoissonSummationGaussianStatement
import Definitions.hex_ff.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummableStatement
import Definitions.hex_3c.hex_0b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_QuadraticSetupInvariantUnderIsometryStatement
import Definitions.hex_3c.hex_5a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianChangeOfVariablesIsometryStatement
import Definitions.hex_85.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicLevelLatticeCompactOpenStatement
import Definitions.hex_91.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchwartzBruhatSpanIndicatorsStatement
import Definitions.hex_b5.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMatrixSymmetricPosdefImagStatement
import Definitions.hex_94.hex_58.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianFourierTransformFormulaStatement
import Definitions.hex_fb.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealIntegralBasisExistsStatement
import Definitions.hex_64.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeCosetParametrizationStatement
import Definitions.hex_5d.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DualLatticeMembershipTraceStatement
import Definitions.hex_fd.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DualLatticeParametrizationStatement
import Definitions.hex_2d.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramTransposeDualTraceIdentityStatement
import Definitions.hex_86.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicCharacterExponentialFormulaStatement
import Definitions.hex_5e.hex_ca.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeMatrixDeterminantFormulaStatement
import Definitions.hex_6d.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicLatticeMeasureFormulaStatement
import Definitions.hex_7d.hex_f0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionAutomorphy
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.ThW
open scoped ENNReal NNReal MatrixGroups Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThW
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.ThW.core [MeasurableSpace (A F)] [BorelSpace (A F)] {lf : Measure (A F)}
    (hl : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1) {ψ : AddChar (A F) ℂ} (hψ : IsStdChar F ψ)
    {M : ℕ} {B : Matrix ι ι F} {ρ : InfinitePlace F → (F →+* ℝ)}
    {P : InfinitePlace F → Matrix ι ι ℝ} (hQ : QSetup M B ρ P)
    (hV : NADual (ι → A F) (chiB ψ (Bf B)) (muF B lf)) {φ : (ι → A F) → ℂ} (hφ : SB φ)
    {τ : InfinitePlace F → ℂ} (hτ : ∀ w, 0 < (τ w).im) :
    cG B ρ P τ * theta B ρ P 1 (fun _ => 1) (fou (chiB ψ (Bf B)) (muF B lf) φ)
      (fun w => -(τ w)⁻¹) = theta B ρ P 1 (fun _ => 1) φ τ := by sorry
