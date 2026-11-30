-- Prove2me | Theorems.hex_14.hex_6e.Thm_GlobalTheory_CompanionTheory_SatPow_chiDeltaU_ne_zero
-- name    : GlobalTheory.CompanionTheory.SatPow.chiDeltaU_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:39.345372+00:00
-- url     : https://prove2.me/theorems/146ee75a-89ad-5de3-b969-6c3d039aa236
-- title:
--   Sat Pow: chi Delta U ne zero
-- statement:
--   The Sat Pow construction uses the chi Delta U ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatakePowerNonvanishing.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatakePowerNonvanishing.lean#L114-L120

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_a5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecompositionStatement
import Definitions.hex_5d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreasesStatement
import Definitions.hex_2e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorizationStatement
import Definitions.hex_a1.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriIndexFiniteStatement
import Definitions.hex_96.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantConjugateUnipotentMemStatement
import Definitions.hex_b9.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetRepsOfFactorizationStatement
import Definitions.hex_f0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalZeroOfInjectivePowerStatement
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormulaStatement
import Definitions.hex_33.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakePowerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.chiDeltaU_ne_zero {m : ℕ} {q : ℕ} (hq : (q : ℂ) ≠ 0) {α : Fin m → ℂ} (hα : ∀ i, α i ≠ 0) (b : GU σ n) :
    chiDeltaU q α b ≠ 0 := by sorry
