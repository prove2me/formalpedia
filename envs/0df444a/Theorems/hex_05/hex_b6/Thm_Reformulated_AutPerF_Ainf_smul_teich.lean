-- Prove2me | Theorems.hex_05.hex_b6.Thm_Reformulated_AutPerF_Ainf_smul_teich
-- name    : Reformulated.AutPerF.Ainf.smul_teich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:46.929853+00:00
-- url     : https://prove2.me/theorems/05b6d304-acb7-4060-ab2e-32cfb573efc2
-- title:
--   Ainf: smul teich
-- statement:
--   The Ainf construction uses the smul teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L136-L137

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

theorem Reformulated.AutPerF.Ainf.smul_teich (g : G) (x : Tilt p R) : g • Ainf.teich p x = Ainf.teich p (g • x) := by sorry
