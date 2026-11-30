-- Prove2me | Theorems.hex_1d.hex_73.Thm_P2M_LateralTheory_DivDb_EnvStab__coe_inv_mul_e26b3d9843f2
-- name    : P2M_LateralTheory_DivDb_EnvStab__coe_inv_mul_e26b3d9843f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:16.612958+00:00
-- url     : https://prove2.me/theorems/1d73ac7e-e202-50a8-9bcb-f3ff0224ae6b
-- title:
--   P2 M Lateral Theory Div Db Env Stab  coe inv mul e26b3d9843f2: P2 M Lateral Theory Div Db Env Stab  coe inv mul e26b3d9843f2
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  coe inv mul e26b3d9843f2 construction uses the P2 M Lateral Theory Div Db Env Stab  coe inv mul e26b3d9843f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L27-L29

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

theorem P2M_LateralTheory_DivDb_EnvStab__coe_inv_mul_e26b3d9843f2 (ρ : Γ →* GL (Fin N) C) (g : Γ) :
    ((ρ g⁻¹ : GL (Fin N) C) : Mat C N) * ((ρ g : GL (Fin N) C) : Mat C N) = 1 := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«coe_inv_mul» := P2M_LateralTheory_DivDb_EnvStab__coe_inv_mul_e26b3d9843f2
