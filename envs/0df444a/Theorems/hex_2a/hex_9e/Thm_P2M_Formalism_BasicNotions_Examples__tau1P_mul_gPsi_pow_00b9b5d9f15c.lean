-- Prove2me | Theorems.hex_2a.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c
-- name    : P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:23:58.866351+00:00
-- url     : https://prove2.me/theorems/2a9e8c8d-596f-5d25-b9b4-4350dcb13646
-- title:
--   P2 M Formalism Basic Notions Examples  tau1 P mul g Psi pow 00b9b5d9f15c: P2 M Formalism Basic Notions Examples  tau1 P mul g Psi pow 00b9b5d9f15c
-- statement:
--   The P2 M Formalism Basic Notions Examples  tau1 P mul g Psi pow 00b9b5d9f15c construction uses the P2 M Formalism Basic Notions Examples  tau1 P mul g Psi pow 00b9b5d9f15c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L37-L47

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}

theorem P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c (S : Served D.host p) (t0 : HH D) (s : ℕ) :
    tau1P D.R.toFrame t0 * gPsi S ^ s = tau1P D.R.toFrame (t0 + s • hP D p) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«tau1P_mul_gPsi_pow» := P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c
