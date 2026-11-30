-- Prove2me | Theorems.hex_1e.hex_d5.Thm_GlobalTheory_ExtFunctor_extMap_comp
-- name    : GlobalTheory.ExtFunctor.extMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:42.973342+00:00
-- url     : https://prove2.me/theorems/1ed5fb1f-221b-443d-828e-0a530be2a37d
-- title:
--   Ext Functor: ext Map comp
-- statement:
--   The Ext Functor construction uses the ext Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L180-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L180-L184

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

theorem GlobalTheory.ExtFunctor.extMap_comp {m : ℕ} (φ ψ : Matrix (Fin m) (Fin m) ℂ) :
    extMap φ ∘L extMap ψ = extMap (ψ * φ) := by sorry
