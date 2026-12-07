-- Prove2me | Theorems.hex_48.hex_47.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_mem_of_Psi_ne
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish.mem_of_Psi_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:49:06.708816+00:00
-- url     : https://prove2.me/theorems/48476476-a690-5b18-8988-34aa201f1b93
-- title:
--   Vanish: mem of Psi ne
-- statement:
--   The Vanish construction uses the mem of Psi ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionBoundedLargeNorm.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionBoundedLargeNorm.lean#L132-L144

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_18.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleEqNormModuleStatement
import Definitions.hex_79.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBoundedOnCompactStatement
import Definitions.hex_33.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionBoundedLargeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
open GlobalTheory.CompanionTheory.SW.WBox (cK)

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish.mem_of_Psi_ne {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (φ : (Fin 1 → Fin 1 → Ainf F ⊗[F] E) → ℝ)
    (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E))
    (Y : Fin 1 → Fin 1 → AF F ⊗[F] E) (h : Psi φ A Y ≠ 0) :
    (∀ v, projV v (projFin Y) ∈ A v) ∧ projInf Y ∈ tsupport φ := by sorry
