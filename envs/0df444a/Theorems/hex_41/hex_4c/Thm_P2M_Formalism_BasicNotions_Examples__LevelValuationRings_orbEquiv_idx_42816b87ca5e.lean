-- Prove2me | Theorems.hex_41.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:37:34.164389+00:00
-- url     : https://prove2.me/theorems/414c2abf-d8e6-4884-b81e-a4933dea44d8
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Equiv idx 42816b87ca5e: P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Equiv idx 42816b87ca5e
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Equiv idx 42816b87ca5e construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Equiv idx 42816b87ca5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L74-L77

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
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
variable {G : Type} [Group G] [Finite G] (g : G)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e (T : Set G) (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo g)) T) {x : G}
    (hx : x ∈ T) (s : Fin (orderOf g)) : orbEquiv g T ⟨orbIdx g x, s⟩ = x * g ^ (s : ℕ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«orbEquiv_idx» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e
