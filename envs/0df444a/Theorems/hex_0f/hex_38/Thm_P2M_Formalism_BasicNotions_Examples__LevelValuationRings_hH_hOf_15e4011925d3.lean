-- Prove2me | Theorems.hex_0f.hex_38.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hH_hOf_15e4011925d3
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hH_hOf_15e4011925d3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:56:12.549506+00:00
-- url     : https://prove2.me/theorems/0f385bc2-eb45-4c58-b985-de2c5c1617c2
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings h H h Of 15e4011925d3: P2 M Formalism Basic Notions Examples  Level Valuation Rings h H h Of 15e4011925d3
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings h H h Of 15e4011925d3 construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings h H h Of 15e4011925d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L152-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L152-L158

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_46.hex_66.Thm_Formalism_FrobeniusOrbits_EFG_coprime_two_pow
import Theorems.hex_26.hex_78.Thm_Formalism_FrobeniusOrbits_Group_coprime_two_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {R : Ranks} (H : Host R) (p : ℕ)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hH_hOf_15e4011925d3 (hp : p.Prime) (hN : ¬ p ∣ H.condN) (h2 : p ≠ 2) :
    R.hH (hOf H p) = hcl R.e (ZMod.unitOfCoprime p (coprime_two_pow (R := R) p hp h2)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«hH_hOf» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hH_hOf_15e4011925d3
