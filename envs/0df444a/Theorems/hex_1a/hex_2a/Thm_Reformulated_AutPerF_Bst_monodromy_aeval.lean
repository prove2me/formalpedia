-- Prove2me | Theorems.hex_1a.hex_2a.Thm_Reformulated_AutPerF_Bst_monodromy_aeval
-- name    : Reformulated.AutPerF.Bst.monodromy_aeval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:02:14.858878+00:00
-- url     : https://prove2.me/theorems/1a2a8e9c-d91f-512a-b283-5934c2288a62
-- title:
--   Bst: monodromy aeval
-- statement:
--   The Bst construction uses the monodromy aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L197-L199

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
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
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
open Reformulated.AutPerF.Bst
open Polynomial

theorem Reformulated.AutPerF.Bst.monodromy_aeval (ϖ : PFlat p R) (f : (Bcris p R)[X]) :
    monodromy p R (aeval (logFlat ϖ) f) = -aeval (logFlat ϖ) (derivative f) := by sorry
