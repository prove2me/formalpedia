-- Prove2me | Theorems.hex_14.hex_12.Thm_Reformulated_AutPerF_Ainf_smul_frob
-- name    : Reformulated.AutPerF.Ainf.smul_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:53.892313+00:00
-- url     : https://prove2.me/theorems/1412310e-aaa2-42ea-86eb-c9c0dcb6a2b5
-- title:
--   Ainf: smul frob
-- statement:
--   The Ainf construction uses the smul frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L187-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L187-L188

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
omit [IsAdicComplete (span {(p : R)}) R]

theorem Reformulated.AutPerF.Ainf.smul_frob (g : G) (x : Ainf p R) : g • Ainf.frob p R x = Ainf.frob p R (g • x) := by sorry
