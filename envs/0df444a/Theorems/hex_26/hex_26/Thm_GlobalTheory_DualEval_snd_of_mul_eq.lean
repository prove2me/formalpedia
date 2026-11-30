-- Prove2me | Theorems.hex_26.hex_26.Thm_GlobalTheory_DualEval_snd_of_mul_eq
-- name    : GlobalTheory.DualEval.snd_of_mul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:30:20.066709+00:00
-- url     : https://prove2.me/theorems/2626383f-1919-412b-9a0b-7ee8bd2b9f7a
-- title:
--   Dual Eval: snd of mul eq
-- statement:
--   The Dual Eval construction uses the snd of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L20-L26

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval

theorem GlobalTheory.DualEval.snd_of_mul_eq {K : Type} [Field K] (u t s : DualNumber K) (ht : t.fst ≠ 0)
    (e : u * t = s) : u.snd = (s.snd - s.fst / t.fst * t.snd) / t.fst := by sorry
