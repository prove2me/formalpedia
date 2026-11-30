-- Prove2me | Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single
-- name    : GlobalTheory.ExtFunctor.extMap_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:28.200423+00:00
-- url     : https://prove2.me/theorems/030370c9-996e-5abf-8a76-fbc04c60cdba
-- title:
--   Ext Functor: ext Map single
-- statement:
--   The Ext Functor construction uses the ext Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L147-L152

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.ExtFunctor.extMap_single (φ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) :
    extMap φ (Pi.single S 1) = genProd φ S := by sorry
