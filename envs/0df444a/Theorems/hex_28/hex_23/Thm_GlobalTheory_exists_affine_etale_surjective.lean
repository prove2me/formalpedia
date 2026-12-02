-- Prove2me | Theorems.hex_28.hex_23.Thm_GlobalTheory_exists_affine_etale_surjective
-- name    : GlobalTheory.exists_affine_etale_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:24:53.229764+00:00
-- url     : https://prove2.me/theorems/28236bf3-1860-5643-84ca-bc424e3fb2d7
-- title:
--   Global Theory: exists affine etale surjective
-- statement:
--   The Global Theory construction uses the exists affine etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineEtaleSurjective.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineEtaleSurjective.lean#L7-L13

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_28.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.exists_affine_etale_surjective :
    ∀ (W : Scheme.{0}) [CompactSpace W], ∃ (V : Scheme.{0}) (f : V ⟶ W), IsAffine V ∧ Etale f ∧ Surjective f := by sorry
