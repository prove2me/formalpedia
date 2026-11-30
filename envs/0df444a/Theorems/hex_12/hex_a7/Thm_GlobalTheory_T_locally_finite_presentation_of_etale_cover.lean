-- Prove2me | Theorems.hex_12.hex_a7.Thm_GlobalTheory_T_locally_finite_presentation_of_etale_cover
-- name    : GlobalTheory.T.locally_finite_presentation_of_etale_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:20:45.652972+00:00
-- url     : https://prove2.me/theorems/12a7ed15-cf24-5186-88e1-c5f78a0a9b03
-- title:
--   T: locally finite presentation of etale cover
-- statement:
--   The T construction uses the locally finite presentation of etale cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCoverStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCoverStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCover
import Mathlib
import Definitions.hex_7b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCoverStatement
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.locally_finite_presentation_of_etale_cover : ∀ (X Y Z : Scheme.{0}) (h : X ⟶ Y) (f : Y ⟶ Z), Etale h → Surjective h → Etale (h ≫ f) → IsFinite (h ≫ f) → IsSeparated f → LocallyOfFiniteType f → LocallyOfFinitePresentation f := by sorry
