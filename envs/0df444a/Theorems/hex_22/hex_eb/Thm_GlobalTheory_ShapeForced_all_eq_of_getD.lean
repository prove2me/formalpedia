-- Prove2me | Theorems.hex_22.hex_eb.Thm_GlobalTheory_ShapeForced_all_eq_of_getD
-- name    : GlobalTheory.ShapeForced.all_eq_of_getD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:48:15.073712+00:00
-- url     : https://prove2.me/theorems/22eba552-21fe-5d2d-a3b5-650775ea6a9a
-- title:
--   Shape Forced: all eq of get D
-- statement:
--   The Shape Forced construction uses the all eq of get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeForcedLambda.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeForcedLambda.lean#L20-L25

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.ShapeForced
open Formalism.BasicNotions.TH

theorem GlobalTheory.ShapeForced.all_eq_of_getD {L : List ℚ} {n : ℕ} {v : ℚ} (hn : L.length = n) (h : ∀ i < n, L.getD i 0 = v) :
    ∀ x ∈ L, x = v := by sorry
