-- Prove2me | Theorems.hex_0e.hex_0c.Thm_GlobalTheory_T_tateTwistOneToRootsOfUnity_sections_injective
-- name    : GlobalTheory.T.tateTwistOneToRootsOfUnity_sections_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:06:52.929646+00:00
-- url     : https://prove2.me/theorems/0e0c901e-ec46-511f-9211-06b5272e83c7
-- title:
--   T: tate Twist One To Roots Of Unity sections injective
-- statement:
--   The T construction uses the tate Twist One To Roots Of Unity sections injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjective
import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.MuTw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwistOneToRootsOfUnity_sections_injective : ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Injective ((etaS q).hom.app (op U)).hom := by sorry
