-- Prove2me | Theorems.hex_05.hex_53.Thm_Reformulated_AutPerF_BdRPlus_smul_mem_fil
-- name    : Reformulated.AutPerF.BdRPlus.smul_mem_fil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:56.59589+00:00
-- url     : https://prove2.me/theorems/0553e3c7-b3c5-5a05-9a38-69f470eb9e98
-- title:
--   Bd RPlus: smul mem fil
-- statement:
--   The Bd RPlus construction uses the smul mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L200-L201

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

theorem Reformulated.AutPerF.BdRPlus.smul_mem_fil (g : G) {n : ℕ} {x : BdRPlus p R} (hx : x ∈ BdRPlus.fil p R n) :
    g • x ∈ BdRPlus.fil p R n := by sorry
