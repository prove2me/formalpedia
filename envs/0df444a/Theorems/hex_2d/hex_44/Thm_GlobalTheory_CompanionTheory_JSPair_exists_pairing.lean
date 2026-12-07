-- Prove2me | Theorems.hex_2d.hex_44.Thm_GlobalTheory_CompanionTheory_JSPair_exists_pairing
-- name    : GlobalTheory.CompanionTheory.JSPair.exists_pairing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:18:54.801524+00:00
-- url     : https://prove2.me/theorems/2d44fabf-1dbe-5911-ab24-2385a8d94bee
-- title:
--   JSPair: exists pairing
-- statement:
--   The JSPair construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCharacterRealPairing.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCharacterRealPairing.lean#L22-L48

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSInf
import Definitions.hex_fb.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSPair

theorem GlobalTheory.CompanionTheory.JSPair.exists_pairing : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ} {ψ : AddChar (Ad E) ℂ}, S8 → StdPsi ψ → ∃ β : (Fin k → Cinf E) →L[ℝ] (Fin k → Cinf E) →L[ℝ] ℝ, (∀ y, (∀ x, β x y = 0) → y = 0) ∧ ∀ x z : Fin k → Cinf E, ψ (sInf E (∑ i, x i * z i)) = Complex.exp (-((β x z : ℝ) : ℂ) * Complex.I) := by sorry
