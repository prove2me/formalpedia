-- Prove2me | Theorems.hex_3d.hex_66.Thm_P2M_GlobalTheory_BertiniNoether_eval__mem_valuationSubring_f16737473ec7
-- name    : P2M_GlobalTheory_BertiniNoether_eval__mem_valuationSubring_f16737473ec7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:54:43.22111+00:00
-- url     : https://prove2.me/theorems/3d66113e-bc3d-56bb-95d1-2a384c126438
-- title:
--   P2 M Global Theory Bertini Noether eval  mem valuation Subring f16737473ec7: P2 M Global Theory Bertini Noether eval  mem valuation Subring f16737473ec7
-- statement:
--   The P2 M Global Theory Bertini Noether eval  mem valuation Subring f16737473ec7 construction uses the P2 M Global Theory Bertini Noether eval  mem valuation Subring f16737473ec7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringLeOfResidueIndependent.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringLeOfResidueIndependent.lean#L16-L21

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringLeOfResidueIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.BertiniNoether

theorem P2M_GlobalTheory_BertiniNoether_eval__mem_valuationSubring_f16737473ec7 {F : Type} [Field F] {L : Type} [Field L] [Algebra F L] {t ω : L}
    {V : ValuationSubring F} {W : ValuationSubring L} (h : ∀ a : F, algebraMap F L a ∈ W ↔ a ∈ V)
    (ht : t ∈ W) (hω : ω ∈ W) (R : Polynomial (Polynomial F)) (hR : ∀ i j, (R.coeff i).coeff j ∈ V) :
    R.eval₂ (Polynomial.aeval t).toRingHom ω ∈ W := by sorry

alias «GlobalTheory».«BertiniNoether».«eval₂_mem_valuationSubring» := P2M_GlobalTheory_BertiniNoether_eval__mem_valuationSubring_f16737473ec7
