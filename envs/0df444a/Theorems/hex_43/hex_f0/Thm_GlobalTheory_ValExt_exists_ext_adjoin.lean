-- Prove2me | Theorems.hex_43.hex_f0.Thm_GlobalTheory_ValExt_exists_ext_adjoin
-- name    : GlobalTheory.ValExt.exists_ext_adjoin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:14.12223+00:00
-- url     : https://prove2.me/theorems/43f09f20-4efd-4775-b125-eeb3ea09f0d1
-- title:
--   Val Ext: exists ext adjoin
-- statement:
--   The Val Ext construction uses the exists ext adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHom.lean#L79-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHom.lean#L79-L106

import Mathlib
import Definitions.hex_e2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ValExt

theorem GlobalTheory.ValExt.exists_ext_adjoin (Ω k : Type) [Field Ω] [Field k] [IsAlgClosed k] (A : Subring Ω) (h : A →+* k)
    (hloc : ∀ a : A, h a ≠ 0 → (a : Ω)⁻¹ ∈ A) (y : Ω) (M : Ideal (Algebra.adjoin A {y})) [M.IsMaximal]
    (hM : RingHom.ker h ≤ M.comap (algebraMap A (Algebra.adjoin A {y}))) :
    ∃ h' : Algebra.adjoin A {y} →+* k, ∀ a : A, h' (algebraMap A _ a) = h a := by sorry
