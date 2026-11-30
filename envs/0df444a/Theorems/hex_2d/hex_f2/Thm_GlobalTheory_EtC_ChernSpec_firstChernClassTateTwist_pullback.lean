-- Prove2me | Theorems.hex_2d.hex_f2.Thm_GlobalTheory_EtC_ChernSpec_firstChernClassTateTwist_pullback
-- name    : GlobalTheory.EtC.ChernSpec.firstChernClassTateTwist_pullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:50:05.274209+00:00
-- url     : https://prove2.me/theorems/2df20640-6991-5d03-8570-5fb594c960f7
-- title:
--   Chern Spec: first Chern Class Tate Twist pullback
-- statement:
--   The Chern Spec construction uses the first Chern Class Tate Twist pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistCocycleUniqueNaturalAddi.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistCocycleUniqueNaturalAddi.lean#L92-L102

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ChernSpec
open GlobalTheory.EtC.ClsSpec
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.EtC.ChernSpec.firstChernClassTateTwist_pullback (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (L : E' ⟶ ofCat (glCat 1)) (hE' : Inv q E') :
    pull _ f _ _ (c1 q L) = c1 q (f ≫ L) := by sorry
