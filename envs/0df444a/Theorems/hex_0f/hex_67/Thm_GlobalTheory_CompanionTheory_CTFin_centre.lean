-- Prove2me | Theorems.hex_0f.hex_67.Thm_GlobalTheory_CompanionTheory_CTFin_centre
-- name    : GlobalTheory.CompanionTheory.CTFin.centre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:26:17.845799+00:00
-- url     : https://prove2.me/theorems/0f67339e-88cf-587c-a1dd-5142c55e5913
-- title:
--   CTFin: centre
-- statement:
--   The CTFin construction uses the centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermFiniteOfSmaller.lean#L59-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermFiniteOfSmaller.lean#L59-L104

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_02.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariantStatement
import Definitions.hex_72.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormulaStatement
import Definitions.hex_86.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormulaStatement
import Definitions.hex_d0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermKFiniteCoefficientStatement
import Definitions.hex_a0.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowthStatement
import Definitions.hex_40.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterionStatement
import Definitions.hex_ef.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnseenStatementAStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDeterminingStatement
import Definitions.hex_9a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparatelyFiniteDimFunctionsFiniteStatement
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermCofiniteIdealTransferStatement
import Definitions.hex_ab.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnseenStatementBStatement
import Definitions.hex_79.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficientsStatement
import Definitions.hex_49.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonicStatement
import Definitions.hex_77.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilatorStatement
import Definitions.hex_52.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSumStatement
import Definitions.hex_ee.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommuteStatement
import Definitions.hex_d4.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliUnseenStatementStatement
import Definitions.hex_a6.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishingStatement
import Definitions.hex_43.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdealStatement
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.centre (J : Set (Module.End ℂ (Sm E (r + s)))) (hJ : Cofin J) :
    ∃ (J₁ : Set (Module.End ℂ (Sm E r))) (J₂ : Set (Module.End ℂ (Sm E s))), Cofin J₁ ∧ Cofin J₂ ∧
    (∀ F : Sm E (r + s), (∀ (x : BlockIx (r + s) r → Ad E) (g : GA E (r + s)), F.1 (unip x * g) = F.1 g) → (∀ z ∈ J, z F = 0) →
      ∀ G : Sm E r, (∀ m, G.1 m = F.1 (lev (Ad E) r s (m, 1))) → ∀ z ∈ J₁, z G = 0) ∧
    (∀ F : Sm E (r + s), (∀ (x : BlockIx (r + s) r → Ad E) (g : GA E (r + s)), F.1 (unip x * g) = F.1 g) → (∀ z ∈ J, z F = 0) →
      ∀ G : Sm E s, (∀ m, G.1 m = F.1 (lev (Ad E) r s (1, m))) → ∀ z ∈ J₂, z G = 0) := by sorry
