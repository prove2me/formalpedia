-- Prove2me | Theorems.hex_23.hex_0a.Thm_Reformulated_AutPerF_Bst_monodromy_eq_zero_iff
-- name    : Reformulated.AutPerF.Bst.monodromy_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:50.14505+00:00
-- url     : https://prove2.me/theorems/230a3517-4489-47c0-ae09-a2c4ab1ff259
-- title:
--   Bst: monodromy eq zero iff
-- statement:
--   The Bst construction uses the monodromy eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L263-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L263-L273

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
variable [IsDomain R] [CharZero R] [ValuationRing R]
variable [IsAlgClosed (FractionRing R)]

theorem Reformulated.AutPerF.Bst.monodromy_eq_zero_iff (x : Bst p R) :
    monodromy p R x = 0 ↔ x ∈ Set.range (algebraMap (Bcris p R) (Bst p R)) := by sorry
