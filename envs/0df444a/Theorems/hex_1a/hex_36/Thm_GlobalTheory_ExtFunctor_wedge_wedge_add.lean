-- Prove2me | Theorems.hex_1a.hex_36.Thm_GlobalTheory_ExtFunctor_wedge_wedge_add
-- name    : GlobalTheory.ExtFunctor.wedge_wedge_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:28.76353+00:00
-- url     : https://prove2.me/theorems/1a36219b-e73f-58a0-94ed-40c738a52867
-- title:
--   Ext Functor: wedge wedge add
-- statement:
--   The Ext Functor construction uses the wedge wedge add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L38-L50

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

theorem GlobalTheory.ExtFunctor.wedge_wedge_add (k l : Fin m) (w : Ext m) :
    wedge k (wedge l w) + wedge l (wedge k w) = 0 := by sorry
