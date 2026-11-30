-- Prove2me | Theorems.hex_1e.hex_d1.Thm_P2M_GlobalTheory_HilbAff_secAlg_toSpec__top_1d4e53b649ce
-- name    : P2M_GlobalTheory_HilbAff_secAlg_toSpec__top_1d4e53b649ce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:39.283392+00:00
-- url     : https://prove2.me/theorems/1ed10fa3-20ac-5cad-8421-5b7ccb7edcce
-- title:
--   P2 M Global Theory Hilb Aff sec Alg to Spec  top 1d4e53b649ce: P2 M Global Theory Hilb Aff sec Alg to Spec  top 1d4e53b649ce
-- statement:
--   The P2 M Global Theory Hilb Aff sec Alg to Spec  top 1d4e53b649ce construction uses the P2 M Global Theory Hilb Aff sec Alg to Spec  top 1d4e53b649ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomAffineHilbertBaseSectionRingHom.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomAffineHilbertBaseSectionRingHom.lean#L8-L13

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_cb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff

theorem P2M_GlobalTheory_HilbAff_secAlg_toSpec__top_1d4e53b649ce (Z : Scheme.{0}) :
    secAlg Γ(Z, ⊤) Z.toSpecΓ ⊤ = RingHom.id _ := by sorry

alias «GlobalTheory».«HilbAff».«secAlg_toSpecΓ_top» := P2M_GlobalTheory_HilbAff_secAlg_toSpec__top_1d4e53b649ce
