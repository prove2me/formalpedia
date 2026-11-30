-- Prove2me | Theorems.hex_2e.hex_7e.Thm_P2M_LateralTheory_DivDb_DenseAlg__aeval_intertwine_a1bba37ebafd
-- name    : P2M_LateralTheory_DivDb_DenseAlg__aeval_intertwine_a1bba37ebafd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:06.585503+00:00
-- url     : https://prove2.me/theorems/2e7eb403-ba40-58c3-b6dc-8d3ad1d04c55
-- title:
--   P2 M Lateral Theory Div Db Dense Alg  aeval intertwine a1bba37ebafd: P2 M Lateral Theory Div Db Dense Alg  aeval intertwine a1bba37ebafd
-- statement:
--   The P2 M Lateral Theory Div Db Dense Alg  aeval intertwine a1bba37ebafd construction uses the P2 M Lateral Theory Div Db Dense Alg  aeval intertwine a1bba37ebafd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L17-L21

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DenseAlg₂
open LateralTheory.DivDb
variable {C : Type} [Field C]

theorem P2M_LateralTheory_DivDb_DenseAlg__aeval_intertwine_a1bba37ebafd {N n : ℕ} (y : Mat C N) (z : Mat C n) (T : Matrix (Fin N) (Fin n) C)
    (h : y * T = T * z) (q : C[X]) : aeval y q * T = T * aeval z q := by sorry

alias «LateralTheory».«DivDb».«DenseAlg₂».«aeval_intertwine» := P2M_LateralTheory_DivDb_DenseAlg__aeval_intertwine_a1bba37ebafd
