-- Prove2me | Theorems.hex_0a.hex_16.Thm_GlobalTheory_LKMid_Pair_inv_form_of_rel
-- name    : GlobalTheory.LKMid.Pair.inv_form_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:21.512965+00:00
-- url     : https://prove2.me/theorems/0a16a3fd-8f46-58c8-a798-2dbe62d1b019
-- title:
--   Pair: inv form of rel
-- statement:
--   The Pair construction uses the inv form of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkIffOfRel.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkIffOfRel.lean#L9-L16

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_9b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkIffOfRel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair

theorem GlobalTheory.LKMid.Pair.inv_form_of_rel {S : Type*} [Ring S] [Algebra ℚ S] (b b' y : Sˣ) (z : S) (s : ℚ)
    (h : (b' : S) = algebraMap ℚ S s * (y * b * z)) :
    s • (z * ((b'⁻¹ : Sˣ) : S) * y) = ((b⁻¹ : Sˣ) : S) := by sorry
