-- Prove2me | Theorems.hex_00.hex_ec.Thm_LateralTheory_DivDb_FinPolyPf_root_sub
-- name    : LateralTheory.DivDb.FinPolyPf.root_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:21.348948+00:00
-- url     : https://prove2.me/theorems/00ec1932-cfc1-5de7-a99c-f14243014842
-- title:
--   Fin Poly Pf: root sub
-- statement:
--   The Fin Poly Pf construction uses the root sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L9-L20

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinPolyPf
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
omit [IsAlgClosed K]

theorem LateralTheory.DivDb.FinPolyPf.root_sub (x : Matrix (Fin n) (Fin n) K) (P : K[X]) (hP : P ≠ 0) (hx : aeval x P = 0) :
    x.charpoly.roots ⊆ P.roots := by sorry
