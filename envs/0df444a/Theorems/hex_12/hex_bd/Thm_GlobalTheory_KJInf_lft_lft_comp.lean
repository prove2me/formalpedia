-- Prove2me | Theorems.hex_12.hex_bd.Thm_GlobalTheory_KJInf_lft_lft_comp
-- name    : GlobalTheory.KJInf.lft_lft_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:51.31182+00:00
-- url     : https://prove2.me/theorems/12bdb92d-5f3b-55a6-b6c5-d6a5edca1f78
-- title:
--   KJInf: lft lft comp
-- statement:
--   The KJInf construction uses the lft lft comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockSubstitutionIdentities.lean#L46-L55

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.KJInf.lft_lft_comp (g g' : ι → Matrix (Fin a) (Fin a) ℂ) :
    (lft g).comp (lft g') = lft (fun τ => g' τ * g τ) := by sorry
