-- Prove2me | Theorems.hex_0b.hex_57.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyPf_span_cons
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyPf.span_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:35.812389+00:00
-- url     : https://prove2.me/theorems/0b57dd77-0092-5aa6-9688-902b313aa4d8
-- title:
--   Htpy Pf: span cons
-- statement:
--   The Htpy Pf construction uses the span cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L55-L57

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyPf.span_cons {A : Type} [CommRing A] (x : A) (t : List A) :
    Ideal.span {a | a ∈ x :: t} = Ideal.span {x} ⊔ Ideal.span {a | a ∈ t} := by sorry
