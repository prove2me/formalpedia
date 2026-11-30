-- Prove2me | Theorems.hex_20.hex_94.Thm_GlobalTheory_SchlessingerFlat_isPushout_of_surjective_of_ker
-- name    : GlobalTheory.SchlessingerFlat.isPushout_of_surjective_of_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:38.092149+00:00
-- url     : https://prove2.me/theorems/2094b874-de78-49c9-b8d3-ad3ff91f64f7
-- title:
--   Schlessinger Flat: is Pushout of surjective of ker
-- statement:
--   The Schlessinger Flat construction uses the is Pushout of surjective of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchlessingerFlatFibreProduct.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchlessingerFlatFibreProduct.lean#L15-L45

import Mathlib
import Definitions.hex_29.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorInjectiveOfPowSmulEqBot
import Definitions.hex_cb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTensorInjectiveOfFlatBaseChangeKerInfStatement
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlatStatement
import Definitions.hex_50.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerFlat

theorem GlobalTheory.SchlessingerFlat.isPushout_of_surjective_of_ker : ∀ {P R B C : CommRingCat.{0}} (a : P ⟶ B) (f : P ⟶ R) (c : B ⟶ C) (a' : R ⟶ C), a ≫ c = f ≫ a' → Function.Surjective f → Function.Surjective c → RingHom.ker c.hom = (RingHom.ker f.hom).map a.hom → IsPushout a f c a' := by sorry
