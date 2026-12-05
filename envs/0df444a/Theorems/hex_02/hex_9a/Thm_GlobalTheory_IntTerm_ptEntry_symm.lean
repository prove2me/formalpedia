-- Prove2me | Theorems.hex_02.hex_9a.Thm_GlobalTheory_IntTerm_ptEntry_symm
-- name    : GlobalTheory.IntTerm.ptEntry_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:21.537876+00:00
-- url     : https://prove2.me/theorems/029a0ff9-cc51-559e-9484-57a6793216e3
-- title:
--   Int Term: pt Entry symm
-- statement:
--   The Int Term construction uses the pt Entry symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L12-L16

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

theorem GlobalTheory.IntTerm.ptEntry_symm : ∀ (bs : List (E × ℕ)) (a b : ℕ), ptEntry bs a b = ptEntry bs b a
  := by sorry
