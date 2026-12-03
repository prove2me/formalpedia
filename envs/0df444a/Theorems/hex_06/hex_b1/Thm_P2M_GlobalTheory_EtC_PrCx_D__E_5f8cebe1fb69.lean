-- Prove2me | Theorems.hex_06.hex_b1.Thm_P2M_GlobalTheory_EtC_PrCx_D__E_5f8cebe1fb69
-- name    : P2M_GlobalTheory_EtC_PrCx_D__E_5f8cebe1fb69
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:07.838288+00:00
-- url     : https://prove2.me/theorems/06b1f946-aecd-5267-b9ff-be5e83141322
-- title:
--   P2 M Global Theory Et C Pr Cx D  E 5f8cebe1fb69: P2 M Global Theory Et C Pr Cx D  E 5f8cebe1fb69
-- statement:
--   The P2 M Global Theory Et C Pr Cx D  E 5f8cebe1fb69 construction uses the P2 M Global Theory Et C Pr Cx D  E 5f8cebe1fb69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L86-L90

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

theorem P2M_GlobalTheory_EtC_PrCx_D__E_5f8cebe1fb69 (c : Pr N →₀ ℤ) : D₁ N (E N c) = -E N (D₁ N c) := by sorry

alias «GlobalTheory».«EtC».«PrCx».«D₁_E» := P2M_GlobalTheory_EtC_PrCx_D__E_5f8cebe1fb69
