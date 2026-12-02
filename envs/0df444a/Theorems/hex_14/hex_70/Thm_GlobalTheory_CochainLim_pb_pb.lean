-- Prove2me | Theorems.hex_14.hex_70.Thm_GlobalTheory_CochainLim_pb_pb
-- name    : GlobalTheory.CochainLim.pb_pb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:24:56.107461+00:00
-- url     : https://prove2.me/theorems/147023e4-abed-525b-b8b2-98bbdcc66336
-- title:
--   Cochain Lim: pb pb
-- statement:
--   The Cochain Lim construction uses the pb pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContCxOfDegreewise.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContCxOfDegreewise.lean#L20-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContCxOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CochainLim
universe v u w w'
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem GlobalTheory.CochainLim.pb_pb {A B D L : CochainComplex C ℤ} {n : ℤ} (f : A ⟶ B) (g : B ⟶ D) (z : Cochain D L n) :
    pb f (pb g z) = pb (f ≫ g) z := by sorry
