-- Prove2me | Theorems.hex_36.hex_f3.Thm_APFPaper5_K1_Foundation_no_mark_between_in_span
-- name    : APFPaper5.K1.Foundation.no_mark_between_in_span
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:49:59.560719+00:00
-- url     : https://prove2.me/theorems/36f300e3-fa78-5be4-98ac-1bd083749f4f
-- title:
--   When two directions exclude an intermediate score
-- statement:
--   For a real bilinear score, suppose two vectors each score one against themselves and zero against each other in both orders. Let a third unit vector lie in their span, with its scores against the pair, taken with each member of the pair in the first slot, adding to one. Its score against the first member in that same order is zero or one. This applies to the coefficient form of the original occupant’s finite, injectively indexed selection of tested distinctions whenever the supplied coefficient vectors satisfy these conditions.
-- source:
--   Sib v15 frozen source: Theorems/Thm_APFPaper5_K1_rank_three.lean:40; Papers/Paper 05 - Quantum Structure - Hilbert Space and Born Rule/Paper_5_Quantum_Structure_Hilbert_Born_Supplement_v7.33.tex, 353-391;3038-3041; Artifacts_2026-11-12_session/claude/EthanBrooke-01WrrBvu/RULING_three_yeses_2026-11-12.md, 1 and standing

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem APFPaper5.K1.Foundation.no_mark_between_in_span (B : V → V → ℝ) (hB : IsBilinear B) (p p' q : V) (a b : ℝ)
    (hpp : B p p = 1) (hp'p' : B p' p' = 1) (hpp' : B p p' = 0) (hp'p : B p' p = 0)
    (hq : q = a • p + b • p') (hqq : B q q = 1) (hnorm : B p q + B p' q = 1) :
    B p q = 0 ∨ B p q = 1 := by sorry
