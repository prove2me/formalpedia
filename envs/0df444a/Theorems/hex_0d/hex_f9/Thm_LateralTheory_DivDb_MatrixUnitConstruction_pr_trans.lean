-- Prove2me | Theorems.hex_0d.hex_f9.Thm_LateralTheory_DivDb_MatrixUnitConstruction_pr_trans
-- name    : LateralTheory.DivDb.MatrixUnitConstruction.pr_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:43.045491+00:00
-- url     : https://prove2.me/theorems/0df9599f-47b4-5885-aa3c-8b62c7fe3478
-- title:
--   Matrix Unit Construction: pr trans
-- statement:
--   The Matrix Unit Construction construction uses the pr trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L42-L50

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}

theorem LateralTheory.DivDb.MatrixUnitConstruction.pr_trans (hp : Sys p) {i j k : Fin n} {x y x' y' : Mat C N} (h : Pr A p i j x y)
    (h' : Pr A p j k x' y') : Pr A p i k (x * x') (y' * y) := by sorry
