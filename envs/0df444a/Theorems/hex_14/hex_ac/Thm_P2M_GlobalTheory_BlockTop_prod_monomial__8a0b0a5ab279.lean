-- Prove2me | Theorems.hex_14.hex_ac.Thm_P2M_GlobalTheory_BlockTop_prod_monomial__8a0b0a5ab279
-- name    : P2M_GlobalTheory_BlockTop_prod_monomial__8a0b0a5ab279
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:06:19.558486+00:00
-- url     : https://prove2.me/theorems/14ac2d11-6442-56fb-98a1-1feac1299445
-- title:
--   P2 M Global Theory Block Top prod monomial  8a0b0a5ab279: P2 M Global Theory Block Top prod monomial  8a0b0a5ab279
-- statement:
--   The P2 M Global Theory Block Top prod monomial  8a0b0a5ab279 construction uses the P2 M Global Theory Block Top prod monomial  8a0b0a5ab279 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdBlockSymbolDetPow.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdBlockSymbolDetPow.lean#L54-L59

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdBlockSymbolDetPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.BlockTop
variable {α : Type} [Fintype α] [DecidableEq α]

theorem P2M_GlobalTheory_BlockTop_prod_monomial__8a0b0a5ab279 {κ : Type} (s : Finset κ) (f : κ → α × α →₀ ℕ) (c : κ → ℂ) :
    ∏ i ∈ s, (monomial (f i) (c i) : MvPolynomial (α × α) ℂ) = monomial (∑ i ∈ s, f i) (∏ i ∈ s, c i) := by sorry

alias «GlobalTheory».«BlockTop».«prod_monomial'» := P2M_GlobalTheory_BlockTop_prod_monomial__8a0b0a5ab279
