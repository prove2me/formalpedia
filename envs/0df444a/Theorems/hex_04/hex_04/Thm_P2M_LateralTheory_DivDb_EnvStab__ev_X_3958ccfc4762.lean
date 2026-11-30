-- Prove2me | Theorems.hex_04.hex_04.Thm_P2M_LateralTheory_DivDb_EnvStab__ev_X_3958ccfc4762
-- name    : P2M_LateralTheory_DivDb_EnvStab__ev_X_3958ccfc4762
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:12.033134+00:00
-- url     : https://prove2.me/theorems/0404e8d9-32f1-5cde-ab6d-dfaf1dc865d8
-- title:
--   P2 M Lateral Theory Div Db Env Stab  ev X 3958ccfc4762: P2 M Lateral Theory Div Db Env Stab  ev X 3958ccfc4762
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  ev X 3958ccfc4762 construction uses the P2 M Lateral Theory Div Db Env Stab  ev X 3958ccfc4762 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L10-L11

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

theorem P2M_LateralTheory_DivDb_EnvStab__ev_X_3958ccfc4762 (x : Mat C N) (q : Fin N × Fin N) : ev x (MvPolynomial.X q) = x q.1 q.2 := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«ev_X» := P2M_LateralTheory_DivDb_EnvStab__ev_X_3958ccfc4762
