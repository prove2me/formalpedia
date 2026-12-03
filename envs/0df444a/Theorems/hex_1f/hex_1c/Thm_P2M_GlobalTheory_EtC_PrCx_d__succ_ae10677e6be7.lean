-- Prove2me | Theorems.hex_1f.hex_1c.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
-- name    : P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:59:11.814627+00:00
-- url     : https://prove2.me/theorems/1f1cbc19-ad12-5880-9ca0-89cbe6a0ba4d
-- title:
--   P2 M Global Theory Et C Pr Cx d  succ ae10677e6be7: P2 M Global Theory Et C Pr Cx d  succ ae10677e6be7
-- statement:
--   The P2 M Global Theory Et C Pr Cx d  succ ae10677e6be7 construction uses the P2 M Global Theory Et C Pr Cx d  succ ae10677e6be7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L31-L32

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp
variable {N : ℕ}

theorem P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7 {p r : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, r + 1, a, b⟩ : Pr N) = ∑ j : Fin (r + 2), single ⟨p, r, a, δ j ≫ b⟩ ((-1) ^ (j : ℕ)) := by sorry

alias «GlobalTheory».«EtC».«PrCx».«d₂_succ» := P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
