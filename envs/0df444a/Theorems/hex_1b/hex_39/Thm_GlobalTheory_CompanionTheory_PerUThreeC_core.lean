-- Prove2me | Theorems.hex_1b.hex_39.Thm_GlobalTheory_CompanionTheory_PerUThreeC_core
-- name    : GlobalTheory.CompanionTheory.PerUThreeC.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:23.146484+00:00
-- url     : https://prove2.me/theorems/1b39626e-9b68-576c-bc36-59707f8b2d0f
-- title:
--   Per UThree C: core
-- statement:
--   The Per UThree C construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L630-L744
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L630-L744

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC

theorem GlobalTheory.CompanionTheory.PerUThreeC.core (hT : TateFunctionalEquationComplex) (hI : IbpQ) (k : ℕ) (Ψ : Sw) (n : ℤ) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (h : M22) (M : Matrix (Fin 2) (Fin 2) ℂ) (hh : (Matrix.of h).det ≠ 0) (hM : M.det ≠ 0) :
    ∫ t : ℂˣ, chC n s t * ((‖(t : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹ * W2 k (innQ Ψ 1 h (t : ℂ)⁻¹) M ∂mulC =
      (1 / 2 : ℂ) * (-1) ^ n * gC n s * ∫ x : Fin 2 → ℂ, ph n (x 1) * ((‖x 1‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) *
        Ax k Ψ h M x := by sorry
