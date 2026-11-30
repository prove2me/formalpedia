-- Prove2me | Theorems.hex_1b.hex_a2.Thm_LateralTheory_DivDb_FinPolyPf_cp_card
-- name    : LateralTheory.DivDb.FinPolyPf.cp_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:35.437256+00:00
-- url     : https://prove2.me/theorems/1ba29c33-841e-5095-9570-61789ea54d9b
-- title:
--   Fin Poly Pf: cp card
-- statement:
--   The Fin Poly Pf construction uses the cp card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L25-L26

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

theorem LateralTheory.DivDb.FinPolyPf.cp_card (x : Matrix (Fin n) (Fin n) K) : Multiset.card x.charpoly.roots = n := by sorry
