-- Prove2me | Theorems.hex_24.hex_c5.Thm_GlobalTheory_FinClsLoc_BaseChangeCent_shL_apply
-- name    : GlobalTheory.FinClsLoc.BaseChangeCent.shL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:16.201238+00:00
-- url     : https://prove2.me/theorems/24c59f85-3758-5f53-af4d-4a11942f2718
-- title:
--   Base Change Cent: sh L apply
-- statement:
--   The Base Change Cent construction uses the sh L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFixedFieldEmbeddingInjective.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFixedFieldEmbeddingInjective.lean#L21-L21

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFixedFieldEmbeddingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinClsLoc GlobalTheory.FinClsLoc.BaseChangeCent
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinClsLoc.BaseChangeCent.shL_apply (G : HTGroup p) (c : G.C) : shL G c = sh G c := by sorry
