-- Prove2me | Theorems.hex_0f.hex_29.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_card_sub_one_mem_unitFiltration
-- name    : GroundTheory.PAdicHodge.SenTateChar.pow_card_sub_one_mem_unitFiltration
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:55.103939+00:00
-- url     : https://prove2.me/theorems/0f293de0-d32f-5ac2-8ff5-740af6a49184
-- title:
--   Sen Tate Char: pow card sub one mem unit Filtration
-- statement:
--   The Sen Tate Char construction uses the pow card sub one mem unit Filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharUnitPow.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharUnitPow.lean#L117-L120

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]

theorem GroundTheory.PAdicHodge.SenTateChar.pow_card_sub_one_mem_unitFiltration (v : 𝒪[K]ˣ) :
    v ^ (Nat.card 𝓀[K] - 1) ∈ unitFiltration K 1 := by sorry
