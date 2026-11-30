-- Prove2me | Theorems.hex_3b.hex_dd.Thm_GlobalTheory_DiagBlock_kill_monomial
-- name    : GlobalTheory.DiagBlock.kill_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:47:15.610092+00:00
-- url     : https://prove2.me/theorems/3bdd8d75-0a9d-47d5-8fb8-ac02b7751480
-- title:
--   Diag Block: kill monomial
-- statement:
--   The Diag Block construction uses the kill monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DetPowDiagonalRowsBlockJetRestrict.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DetPowDiagonalRowsBlockJetRestrict.lean#L51-L65

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeWeightOfCoeffPow
import Definitions.hex_6a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetPowDiagonalRowsBlockJetRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.DiagBlock
variable {R : Type} [CommRing R] {σ : Type}
open Classical

theorem GlobalTheory.DiagBlock.kill_monomial (S : σ → Prop) [DecidablePred S] (m : σ →₀ ℕ) (c : R) :
    kill S (MvPolynomial.monomial m c) =
      if ∀ x, S x → m x = 0 then MvPolynomial.monomial m c else 0 := by sorry
