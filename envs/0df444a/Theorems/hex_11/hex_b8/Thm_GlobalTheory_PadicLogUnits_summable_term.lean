-- Prove2me | Theorems.hex_11.hex_b8.Thm_GlobalTheory_PadicLogUnits_summable_term
-- name    : GlobalTheory.PadicLogUnits.summable_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:41:55.505362+00:00
-- url     : https://prove2.me/theorems/11b897e9-2b84-5242-9168-c9e3248375a1
-- title:
--   Padic Log Units: summable term
-- statement:
--   The Padic Log Units construction uses the summable term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L42-L43

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.PadicLogUnits.summable_term {y : ℚ_[l]} (hy : ‖y‖ ≤ 1 / 3) : Summable (term y) := by sorry
