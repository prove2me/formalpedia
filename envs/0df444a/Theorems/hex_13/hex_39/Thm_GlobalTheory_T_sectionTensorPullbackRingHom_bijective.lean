-- Prove2me | Theorems.hex_13.hex_39.Thm_GlobalTheory_T_sectionTensorPullbackRingHom_bijective
-- name    : GlobalTheory.T.sectionTensorPullbackRingHom_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:37.143533+00:00
-- url     : https://prove2.me/theorems/13397206-3e42-4b45-95f9-39b48025c90b
-- title:
--   T: section Tensor Pullback Ring Hom bijective
-- statement:
--   The T construction uses the section Tensor Pullback Ring Hom bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionTensorPullbackRingHomBijectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionTensorPullbackRingHomBijectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijective
import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijectiveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sectionTensorPullbackRingHom_bijective : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (U : T.affineOpens), Function.Bijective (GlobalTheory.HilbAff.theta A B g U) := by sorry
