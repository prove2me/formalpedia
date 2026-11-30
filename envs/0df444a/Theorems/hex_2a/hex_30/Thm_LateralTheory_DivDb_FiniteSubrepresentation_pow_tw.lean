-- Prove2me | Theorems.hex_2a.hex_30.Thm_LateralTheory_DivDb_FiniteSubrepresentation_pow_tw
-- name    : LateralTheory.DivDb.FiniteSubrepresentation.pow_tw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:16.675214+00:00
-- url     : https://prove2.me/theorems/2a300de7-5842-5246-918f-296e3335d500
-- title:
--   Finite Subrepresentation: pow tw
-- statement:
--   The Finite Subrepresentation construction uses the pow tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinSubOf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinSubOf.lean#L9-L13

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FiniteSubrepresentation
variable {K : Type} [Field K] {N n : ℕ}

theorem LateralTheory.DivDb.FiniteSubrepresentation.pow_tw (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin n) (Fin n) K) (T : Matrix (Fin N) (Fin n) K)
    (h : X * T = T * Y) (k : ℕ) : X ^ k * T = T * Y ^ k := by sorry
