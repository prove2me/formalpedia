-- Prove2me | Theorems.hex_27.hex_e9.Thm_GlobalTheory_T_cupProduct_cast_mk_of_isAlexanderWhitney
-- name    : GlobalTheory.T.cupProduct_cast_mk_of_isAlexanderWhitney
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:54.16407+00:00
-- url     : https://prove2.me/theorems/27e97ae9-3b0e-5552-9e6f-465c52244fa6
-- title:
--   T: cup Product cast mk of is Alexander Whitney
-- statement:
--   The T construction uses the cup Product cast mk of is Alexander Whitney property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupProductCastMkOfIsAlexanderWhitneyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupProductCastMkOfIsAlexanderWhitneyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductCastMkOfIsAlexanderWhitney
import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_0f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductCastMkOfIsAlexanderWhitneyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cupProduct_cast_mk_of_isAlexanderWhitney : ∀ (q : ℕ) {S : Spc} (i : ℤ) (j : ℕ) (m : ℤ) (α : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q (i - (j : ℤ)))) (m - 2 * (j : ℤ))) (β : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q (j : ℤ))) (2 * (j : ℤ))) (γ : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q i)) m), (twPairI q i (j : ℤ)).IsAW (sub_add_cancel m _) α.1 β.1 γ.1 → ((cup q (CohomologyClass.mk α) (CohomologyClass.mk β)).cast (by ring) (by ring) : Ht q S m i) = CohomologyClass.mk γ := by sorry
