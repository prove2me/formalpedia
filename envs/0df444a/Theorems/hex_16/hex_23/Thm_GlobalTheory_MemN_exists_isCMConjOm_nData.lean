-- Prove2me | Theorems.hex_16.hex_23.Thm_GlobalTheory_MemN_exists_isCMConjOm_nData
-- name    : GlobalTheory.MemN.exists_isCMConjOm_nData
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:16:05.70108+00:00
-- url     : https://prove2.me/theorems/16237a78-44ca-5ffc-8be9-04c2f7e7e30e
-- title:
--   Mem N: exists is CMConj Om n Data
-- statement:
--   The Mem N construction uses the exists is CMConj Om n Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCmConjugationOmega.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCmConjugationOmega.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN

theorem GlobalTheory.MemN.exists_isCMConjOm_nData : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (nd : NData R H what₂), ∃ c : nd.Om ≃+* nd.Om, IsCMConjOm H.E nd.Om c := by sorry
