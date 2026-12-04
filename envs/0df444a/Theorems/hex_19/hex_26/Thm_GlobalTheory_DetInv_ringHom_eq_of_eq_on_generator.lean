-- Prove2me | Theorems.hex_19.hex_26.Thm_GlobalTheory_DetInv_ringHom_eq_of_eq_on_generator
-- name    : GlobalTheory.DetInv.ringHom_eq_of_eq_on_generator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:37:36.274339+00:00
-- url     : https://prove2.me/theorems/1926307a-a9d3-51f6-926e-ce8f2b2d0f4e
-- title:
--   Det Inv: ring Hom eq of eq on generator
-- statement:
--   The Det Inv construction uses the ring Hom eq of eq on generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingDeterminantValue.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingDeterminantValue.lean#L14-L26

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecondStatement
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThirdStatement
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEmbeddingDeterminantPropertyStatement
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuationStatement
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjoinEqTopPadicInt
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
import Definitions.hex_93.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingDeterminantValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.ringHom_eq_of_eq_on_generator {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
    [IsHausdorff (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
    {α : Λ} (hα : Algebra.adjoin ℤ_[p] {α} = ⊤) (σ τ : Λ →+* O) (h : σ α = τ α) : σ = τ := by sorry
