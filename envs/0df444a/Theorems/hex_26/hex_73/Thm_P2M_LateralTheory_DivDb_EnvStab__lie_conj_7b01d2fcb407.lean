-- Prove2me | Theorems.hex_26.hex_73.Thm_P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407
-- name    : P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:12.02598+00:00
-- url     : https://prove2.me/theorems/26737262-3247-5882-b462-0e477cb60d0b
-- title:
--   P2 M Lateral Theory Div Db Env Stab  lie conj 7b01d2fcb407: P2 M Lateral Theory Div Db Env Stab  lie conj 7b01d2fcb407
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  lie conj 7b01d2fcb407 construction uses the P2 M Lateral Theory Div Db Env Stab  lie conj 7b01d2fcb407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L36-L55

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407 (hC : Chain) (ρ : Γ →* GL (Fin N) C) (g : Γ) (Y : Mat C N) (hY : Y ∈ lie ρ) :
    ((ρ g : GL (Fin N) C) : Mat C N) * Y * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N) ∈ lie ρ := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«lie_conj» := P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407
