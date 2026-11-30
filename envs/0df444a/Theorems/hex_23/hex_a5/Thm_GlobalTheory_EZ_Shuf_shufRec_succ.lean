-- Prove2me | Theorems.hex_23.hex_a5.Thm_GlobalTheory_EZ_Shuf_shufRec_succ
-- name    : GlobalTheory.EZ.Shuf.shufRec_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:23.891296+00:00
-- url     : https://prove2.me/theorems/23a5b8d0-c19e-50fd-a108-aa4fde0752c9
-- title:
--   Shuf: shuf Rec succ
-- statement:
--   The Shuf construction uses the shuf Rec succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBisimplicialShuffleOperators.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBisimplicialShuffleOperators.lean#L157-L159

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_37.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Shuf

theorem GlobalTheory.EZ.Shuf.shufRec_succ (cone : ∀ a b n : ℕ, (bo a b ⟶ bo n n) →+ (bo a b ⟶ bo (n + 1) (n + 1))) (n a b : ℕ) :
    shufRec cone (n + 1) a b = if a + b = n + 1 then
      cone a b n (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, dT a b x.1 x.2 ≫ shufRec cone n x.1 x.2) else 0 := by sorry
