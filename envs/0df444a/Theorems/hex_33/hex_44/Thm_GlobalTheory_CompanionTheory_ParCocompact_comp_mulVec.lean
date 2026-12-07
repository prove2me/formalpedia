-- Prove2me | Theorems.hex_33.hex_44.Thm_GlobalTheory_CompanionTheory_ParCocompact_comp_mulVec
-- name    : GlobalTheory.CompanionTheory.ParCocompact.comp_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:05.271512+00:00
-- url     : https://prove2.me/theorems/3344350e-e8c9-5d10-8502-ef6bcc986da4
-- title:
--   Par Cocompact: comp mul Vec
-- statement:
--   The Par Cocompact construction uses the comp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L24-L28

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_86.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
variable {R : Type} [CommRing R] {s : R →+* R} {n r : ℕ} {Jm : Matrix (Fin n) (Fin n) R}
  {Xm Ym : Matrix (Fin n) (Fin r) R} {M N : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.CompanionTheory.ParCocompact.comp_mulVec (s : R →+* R) (P : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (fun i => s ((P *ᵥ x) i)) = (fun i => s (x i)) ᵥ* cT s P := by sorry
