-- Prove2me | Theorems.hex_21.hex_43.Thm_P2M_GlobalTheory_GrassModel_TopRead_toMultiset_injective__4efcb30e6475
-- name    : P2M_GlobalTheory_GrassModel_TopRead_toMultiset_injective__4efcb30e6475
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:02:00.40448+00:00
-- url     : https://prove2.me/theorems/214340c4-2b32-51c2-b46e-667ca9fc33ea
-- title:
--   P2 M Global Theory Grass Model Top Read to Multiset injective  4efcb30e6475: P2 M Global Theory Grass Model Top Read to Multiset injective  4efcb30e6475
-- statement:
--   The P2 M Global Theory Grass Model Top Read to Multiset injective  4efcb30e6475 construction uses the P2 M Global Theory Grass Model Top Read to Multiset injective  4efcb30e6475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffEqTensorSquareTopCoefficient.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffEqTensorSquareTopCoefficient.lean#L41-L43

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open GlobalTheory GlobalTheory.GrassModel GlobalTheory.GrassModel.TopRead
variable {n : ℕ}

theorem P2M_GlobalTheory_GrassModel_TopRead_toMultiset_injective__4efcb30e6475 {α : Type*} [DecidableEq α] :
    Function.Injective (Finsupp.toMultiset : (α →₀ ℕ) → Multiset α) := by sorry

alias «GlobalTheory».«GrassModel».«TopRead».«toMultiset_injective'» := P2M_GlobalTheory_GrassModel_TopRead_toMultiset_injective__4efcb30e6475
