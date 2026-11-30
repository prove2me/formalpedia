-- Prove2me | Theorems.hex_35.hex_62.Thm_GlobalTheory_LKMid_evalQuot_root
-- name    : GlobalTheory.LKMid.evalQuot_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:43.029384+00:00
-- url     : https://prove2.me/theorems/35629267-cbc6-5caa-8911-f499df429153
-- title:
--   LKMid: eval Quot root
-- statement:
--   The LKMid construction uses the eval Quot root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitConjOfMinpolyEq.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitConjOfMinpolyEq.lean#L20-L23

import Mathlib
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitConjOfMinpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKMid.evalQuot_root {F C : Type} [Field F] [Ring C] [Algebra F C] (q : Polynomial F) (x : C)
    (hx : Polynomial.aeval x q = 0) : evalQuot q x hx (AdjoinRoot.root q) = x := by sorry
