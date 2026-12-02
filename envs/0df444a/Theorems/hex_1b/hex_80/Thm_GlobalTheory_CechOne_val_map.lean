-- Prove2me | Theorems.hex_1b.hex_80.Thm_GlobalTheory_CechOne_val_map
-- name    : GlobalTheory.CechOne.val_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:52.212286+00:00
-- url     : https://prove2.me/theorems/1b805800-3f6d-59ae-b32e-29e5efc925c6
-- title:
--   Cech One: val map
-- statement:
--   The Cech One construction uses the val map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L62-L73

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CechOne.val_map (R : Type) [CommRing R] {P Q : PSh} {F : Shv R} (α : P ⟶ Q) (s : (free R).obj Q ⟶ F) (U : Scheme.{0})
    (x : P.obj (op U)) : val ((free R).map α ≫ s) U x = val s U (α.app (op U) x) := by sorry
