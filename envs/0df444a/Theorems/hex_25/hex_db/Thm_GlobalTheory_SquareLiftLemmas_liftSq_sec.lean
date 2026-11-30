-- Prove2me | Theorems.hex_25.hex_db.Thm_GlobalTheory_SquareLiftLemmas_liftSq_sec
-- name    : GlobalTheory.SquareLiftLemmas.liftSq_sec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:08:01.776648+00:00
-- url     : https://prove2.me/theorems/25db3cb9-0f88-5732-9e3a-b3918cf7fd81
-- title:
--   Square Lift Lemmas: lift Sq sec
-- statement:
--   The Square Lift Lemmas construction uses the lift Sq sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomJet.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomJet.lean#L44-L48

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_a4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SquareLiftLemmas
open CategoryTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts

theorem GlobalTheory.SquareLiftLemmas.liftSq_sec {g : ℕ} {O C : Type} [CommRing O] [Algebra ℂ O] [CommRing C] (ρ : O →+* C) (n : Fin g → C)
    (hn : ∀ a b, n a * n b = 0) (D : Fin g → Derivation ℂ O O) (h : O) :
    liftSq ρ n hn (tszeSec D h) = ρ h + ∑ a, ρ (D a h) * n a := by sorry
