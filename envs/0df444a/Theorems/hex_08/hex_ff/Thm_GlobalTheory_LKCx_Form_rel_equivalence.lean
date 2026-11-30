-- Prove2me | Theorems.hex_08.hex_ff.Thm_GlobalTheory_LKCx_Form_rel_equivalence
-- name    : GlobalTheory.LKCx.Form.rel_equivalence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:08.099218+00:00
-- url     : https://prove2.me/theorems/08ff1d6b-3d38-5799-bafc-88ab180d61a7
-- title:
--   Form: rel equivalence
-- statement:
--   The Form construction uses the rel equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotMkEqIffPositiveScalarFormIsomorphic.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotMkEqIffPositiveScalarFormIsomorphic.lean#L8-L25

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_cf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotMkEqIffPositiveScalarFormIsomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.Form

theorem GlobalTheory.LKCx.Form.rel_equivalence {p : ℕ} [Fact p.Prime] (G : HTGroup p) : Equivalence (Form.Rel (G := G)) := by sorry
