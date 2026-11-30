-- Prove2me | Theorems.hex_0f.hex_8f.Thm_P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d
-- name    : P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:27.361581+00:00
-- url     : https://prove2.me/theorems/0f8f29e3-2f14-427e-a8be-9b5b5b46b282
-- title:
--   P2 M Global Theory Et C AWChain d  succ 0ce681c6cf4d: P2 M Global Theory Et C AWChain d  succ 0ce681c6cf4d
-- statement:
--   The P2 M Global Theory Et C AWChain d  succ 0ce681c6cf4d construction uses the P2 M Global Theory Et C AWChain d  succ 0ce681c6cf4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L90-L94

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyDiagonalAndSwapChainMaps
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_EtC_CupSpec_hom_ext_val
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_EtC_CupSpec_sub_val
import Theorems.hex_45.hex_e5.Thm_P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
import Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AWChain
open GlobalTheory.EtC.CupSpec (sub_δ_val δ_sub_val sub_val hom_ext_val)

theorem P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d {N p r : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨p + 1, r, a, b⟩ : Pr N) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (⟨p, r, SimplexCategory.δ i ≫ a, b⟩ : Pr N) (1 : ℤ) := by sorry

alias «GlobalTheory».«EtC».«AWChain».«d₁_succ» := P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d
