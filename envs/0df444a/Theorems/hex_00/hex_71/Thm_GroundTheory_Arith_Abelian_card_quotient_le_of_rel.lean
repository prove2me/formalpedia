-- Prove2me | Theorems.hex_00.hex_71.Thm_GroundTheory_Arith_Abelian_card_quotient_le_of_rel
-- name    : GroundTheory.Arith.Abelian.card_quotient_le_of_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:25.931286+00:00
-- url     : https://prove2.me/theorems/0071b8f1-1b5a-5ffd-80bb-7446b25b4415
-- title:
--   Abelian: card quotient le of rel
-- statement:
--   The Abelian construction uses the card quotient le of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L55-L78

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

theorem GroundTheory.Arith.Abelian.card_quotient_le_of_rel {T : Type*} (s : Finset T) (R : G → T → Prop)
    (hex : ∀ P, P ∉ H → ∃ t ∈ s, R P t)
    (hinj : ∀ P Q t, P ∉ H → Q ∉ H → R P t → R Q t → P - Q ∈ H) :
    Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ s.card + 1 := by sorry
