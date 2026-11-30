-- Prove2me | Theorems.hex_07.hex_c2.Thm_GlobalTheory_ColLie_colDer_mul_X
-- name    : GlobalTheory.ColLie.colDer_mul_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T22:29:16.083608+00:00
-- url     : https://prove2.me/theorems/07c298c6-a072-46a4-89f6-39851dba063f
-- title:
--   Col Lie: col Der mul X
-- statement:
--   The Col Lie construction uses the col Der mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtCoeffFockColumnSubstitutionExp.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtCoeffFockColumnSubstitutionExp.lean#L23-L29

import Mathlib
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtCoeffFockColumnSubstitutionExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.ColLie
open GlobalTheory.MinorFrame
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.ColLie.colDer_mul_X {d a : ℕ} (τ : ι) (S : Matrix (Fin a) (Fin a) ℂ) (R : Pol ι d a) (v : Var ι d a) :
    colDer τ S (R * X v) = colDer τ S R * X v + R * colDer τ S (X v) := by sorry
