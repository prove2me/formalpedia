-- Prove2me | Theorems.hex_47.hex_95.Thm_GlobalTheory_IntTerm_ptMat_monomial
-- name    : GlobalTheory.IntTerm.ptMat_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:26.739548+00:00
-- url     : https://prove2.me/theorems/4795a546-e631-59a3-afa7-f5b7c6f75704
-- title:
--   Int Term: pt Mat monomial
-- statement:
--   The Int Term construction uses the pt Mat monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L76-L86

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]

theorem GlobalTheory.IntTerm.ptMat_monomial {m : ℕ} (w : Point E m) (a : Fin m) :
    ∃ c, ptMat w a c ≠ 0 ∧ (∀ b, b ≠ c → ptMat w a b = 0) ∧ ∀ k, k ≠ a → ptMat w k c = 0 := by sorry
