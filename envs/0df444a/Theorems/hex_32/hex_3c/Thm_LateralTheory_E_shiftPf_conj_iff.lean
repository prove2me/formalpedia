-- Prove2me | Theorems.hex_32.hex_3c.Thm_LateralTheory_E_shiftPf_conj_iff
-- name    : LateralTheory.E.shiftPf.conj_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:34.698176+00:00
-- url     : https://prove2.me/theorems/323ca36d-4087-5306-8c5e-ab4470b74ba7
-- title:
--   shift Pf: conj iff
-- statement:
--   The shift Pf construction uses the conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/shiftPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/shiftPf.lean#L8-L17

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_45.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_shiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.shiftPf

theorem LateralTheory.E.shiftPf.conj_iff {α β γ δ : Type*} (F : α → β) (G : γ → δ) (e1 : α ≃ γ) (e2 : β ≃ δ)
    (h : ∀ x, G (e1 x) = e2 (F x)) :
    (Function.Bijective F ↔ Function.Bijective G) ∧ (Function.Injective F ↔ Function.Injective G) := by sorry
