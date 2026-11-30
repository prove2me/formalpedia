-- Prove2me | Theorems.hex_2d.hex_ab.Thm_GlobalTheory_exists_hom_spec_prod_self_preimage_eq_clopen
-- name    : GlobalTheory.exists_hom_spec_prod_self_preimage_eq_clopen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:32:47.336928+00:00
-- url     : https://prove2.me/theorems/2daba117-5f79-492d-8499-cd40ee4b9aa5
-- title:
--   Global Theory: exists hom spec prod self preimage eq clopen
-- statement:
--   The Global Theory construction uses the exists hom spec prod self preimage eq clopen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomSpecProdSelfPreimageEqClopen.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomSpecProdSelfPreimageEqClopen.lean#L9-L45

import Mathlib
import Definitions.hex_4e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenBasicOpenSpecProdSelfFirstIdempotent
import Definitions.hex_8a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentOfClopen
import Definitions.hex_b5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentEqOfBasicOpenEq
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSpecProdSelfPreimageEqClopen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.AlgConn
open GlobalTheory

theorem GlobalTheory.exists_hom_spec_prod_self_preimage_eq_clopen :
    ∀ (O : Type) [CommRing O] (T : Scheme.{0}) (p : T ⟶ Spec (.of O)) (U : Set T), IsClopen U →
      ∃ h : T ⟶ Spec (.of (O × O)), h ≫ twoπ O = p ∧
        ((h ⁻¹ᵁ (Spec (.of (O × O))).basicOpen (fst1 O) : T.Opens) : Set T) = U := by sorry
