-- Prove2me | Theorems.hex_0b.hex_3a.Thm_LateralTheory_DivDb_ChainPf_ev_lin
-- name    : LateralTheory.DivDb.ChainPf.ev_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:28.400164+00:00
-- url     : https://prove2.me/theorems/0b3afa33-d278-5061-8f82-84a8d3aa37ce
-- title:
--   Chain Pf: ev lin
-- statement:
--   The Chain Pf construction uses the ev lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L22-L24

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}

theorem LateralTheory.DivDb.ChainPf.ev_lin (φ : Mat C N →ₗ[C] Mat C M) (x : Mat C N) (q : Fin M × Fin M) :
    ev x (lin φ q) = φ x q.1 q.2 := by sorry
