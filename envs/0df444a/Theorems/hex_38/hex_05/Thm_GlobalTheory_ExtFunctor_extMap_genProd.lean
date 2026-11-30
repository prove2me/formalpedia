-- Prove2me | Theorems.hex_38.hex_05.Thm_GlobalTheory_ExtFunctor_extMap_genProd
-- name    : GlobalTheory.ExtFunctor.extMap_genProd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:32.737315+00:00
-- url     : https://prove2.me/theorems/38055c4a-ccec-5f8a-9bdc-8c7c6b5f087c
-- title:
--   Ext Functor: ext Map gen Prod
-- statement:
--   The Ext Functor construction uses the ext Map gen Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L173-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L173-L178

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

theorem GlobalTheory.ExtFunctor.extMap_genProd (φ ψ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) :
    extMap φ (genProd ψ S) = genProd (ψ * φ) S := by sorry
