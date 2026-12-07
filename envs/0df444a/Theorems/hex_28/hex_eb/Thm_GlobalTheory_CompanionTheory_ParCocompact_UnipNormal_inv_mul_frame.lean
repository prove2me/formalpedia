-- Prove2me | Theorems.hex_28.hex_eb.Thm_GlobalTheory_CompanionTheory_ParCocompact_UnipNormal_inv_mul_frame
-- name    : GlobalTheory.CompanionTheory.ParCocompact.UnipNormal.inv_mul_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:29.350726+00:00
-- url     : https://prove2.me/theorems/28eb1650-f8b6-5afa-aaeb-1cf4eb1583f1
-- title:
--   Unip Normal: inv mul frame
-- statement:
--   The Unip Normal construction uses the inv mul frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviNormalizesUnipotentTer.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviNormalizesUnipotentTer.lean#L34-L43

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_7b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviNormalizesUnipotentTer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.UnipNormal
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {Xm Ym : Matrix (Fin n) (Fin r) R}

theorem GlobalTheory.CompanionTheory.ParCocompact.UnipNormal.inv_mul_frame {M Mi : Matrix (Fin n) (Fin n) R} (hMi : Mi * M = 1) {d c : Fin r → R}
    (hdc : ∀ i, d i * c i = 1) (e : M * Xm = Xm * diagonal d) : Mi * Xm = Xm * diagonal c := by sorry
