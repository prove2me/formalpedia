-- Prove2me | Theorems.hex_41.hex_25.Thm_GlobalTheory_CompanionTheory_RatFinG_ratF_injective
-- name    : GlobalTheory.CompanionTheory.RatFinG.ratF_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:49.73171+00:00
-- url     : https://prove2.me/theorems/41256a79-4953-5b6d-9ae1-4d4d26f3278c
-- title:
--   Rat Fin G: rat F injective
-- statement:
--   The Rat Fin G construction uses the rat F injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalFinitePlaces.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalFinitePlaces.lean#L65-L69

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_1a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGLMassFormula
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_a5.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPositiveHermitianFormStatement
import Definitions.hex_58.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotientStatement
import Definitions.hex_04.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIffStatement
import Definitions.hex_65.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentRatFCommStatement
import Definitions.hex_83.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizerStatement
import Definitions.hex_3e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompactStatement
import Definitions.hex_5f.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatFinG

theorem GlobalTheory.CompanionTheory.RatFinG.ratF_injective (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    Function.Injective (ratF E n) := by sorry
