-- Prove2me | Theorems.hex_34.hex_cc.Thm_LateralTheory_CohomologicalPurity_span_range_fin_succ
-- name    : LateralTheory.CohomologicalPurity.span_range_fin_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:03.350277+00:00
-- url     : https://prove2.me/theorems/34cc5d27-8ce7-554c-8442-3fb8c92842fd
-- title:
--   Cohomological Purity: span range fin succ
-- statement:
--   The Cohomological Purity construction uses the span range fin succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L44-L46

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.span_range_fin_succ {A : Type} [CommRing A] {r : ℕ} (x : Fin (r + 1) → A) :
    Ideal.span (Set.range x) = Ideal.span (Set.range (fun k : Fin r => x k.castSucc)) ⊔ Ideal.span {x (Fin.last r)} := by sorry
