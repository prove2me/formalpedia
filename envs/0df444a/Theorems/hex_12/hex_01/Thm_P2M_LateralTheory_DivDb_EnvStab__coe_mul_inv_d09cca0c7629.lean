-- Prove2me | Theorems.hex_12.hex_01.Thm_P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629
-- name    : P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:03.369071+00:00
-- url     : https://prove2.me/theorems/1201d58a-ac7d-4fde-853e-a7d5e6aa7f00
-- title:
--   P2 M Lateral Theory Div Db Env Stab  coe mul inv d09cca0c7629: P2 M Lateral Theory Div Db Env Stab  coe mul inv d09cca0c7629
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  coe mul inv d09cca0c7629 construction uses the P2 M Lateral Theory Div Db Env Stab  coe mul inv d09cca0c7629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L23-L25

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

theorem P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629 (ρ : Γ →* GL (Fin N) C) (g : Γ) :
    ((ρ g : GL (Fin N) C) : Mat C N) * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N) = 1 := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«coe_mul_inv» := P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629
