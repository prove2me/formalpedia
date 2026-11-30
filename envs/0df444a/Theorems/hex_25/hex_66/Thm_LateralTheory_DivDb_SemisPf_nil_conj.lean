-- Prove2me | Theorems.hex_25.hex_66.Thm_LateralTheory_DivDb_SemisPf_nil_conj
-- name    : LateralTheory.DivDb.SemisPf.nil_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:45.366146+00:00
-- url     : https://prove2.me/theorems/2566bda5-3678-578b-b8ef-8a648aa64be4
-- title:
--   Semis Pf: nil conj
-- statement:
--   The Semis Pf construction uses the nil conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SemisPf.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SemisPf.lean#L38-L41

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SemisPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.SemisPf.nil_conj (P B Q : Mat C N) (h : Q * P = 1) (hB : IsNilpotent B) : IsNilpotent (P * B * Q) := by sorry
