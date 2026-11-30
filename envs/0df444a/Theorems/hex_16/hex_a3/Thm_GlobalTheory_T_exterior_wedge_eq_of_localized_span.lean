-- Prove2me | Theorems.hex_16.hex_a3.Thm_GlobalTheory_T_exterior_wedge_eq_of_localized_span
-- name    : GlobalTheory.T.exterior_wedge_eq_of_localized_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:39.265132+00:00
-- url     : https://prove2.me/theorems/16a34c01-d0d4-5fc6-8c59-c553e9bf8d85
-- title:
--   T: exterior wedge eq of localized span
-- statement:
--   The T construction uses the exterior wedge eq of localized span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpan
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exterior_wedge_eq_of_localized_span : ∀ (R L M : Type) [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module L M] (S : Submonoid R) (n : ℕ) (g w : Fin n → M), (∀ i, ∃ r ∈ S, ∃ c : Fin n → R, algebraMap R L r • w i = ∑ l, algebraMap R L (c l) • g l) → ∃ r ∈ S, ∃ c : R, algebraMap R L r • ExteriorAlgebra.ιMulti L n w = algebraMap R L c • ExteriorAlgebra.ιMulti L n g := by sorry
