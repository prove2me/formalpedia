-- Prove2me | Theorems.hex_00.hex_ef.Thm_P2M_UpperTheory_Aff_RF_sub__rel_f07424e1c9ae
-- name    : P2M_UpperTheory_Aff_RF_sub__rel_f07424e1c9ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:41.961163+00:00
-- url     : https://prove2.me/theorems/00ef9faa-6784-5d44-899b-951e29df5015
-- title:
--   P2 M Upper Theory Aff RF sub  rel f07424e1c9ae: P2 M Upper Theory Aff RF sub  rel f07424e1c9ae
-- statement:
--   The P2 M Upper Theory Aff RF sub  rel f07424e1c9ae construction uses the P2 M Upper Theory Aff RF sub  rel f07424e1c9ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L94-L96

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff

theorem P2M_UpperTheory_Aff_RF_sub__rel_f07424e1c9ae (X : RF) (P : ∀ {A : Type} [CommRing A], X.obj A → Prop)
    (hP : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {x : X.obj A}, P x → P (X.map f x)) :
    (X.subι P hP).Rel := by sorry

alias «UpperTheory».«Aff».«RF».«subι_rel» := P2M_UpperTheory_Aff_RF_sub__rel_f07424e1c9ae
