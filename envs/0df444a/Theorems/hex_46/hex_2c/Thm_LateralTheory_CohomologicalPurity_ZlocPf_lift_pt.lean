-- Prove2me | Theorems.hex_46.hex_2c.Thm_LateralTheory_CohomologicalPurity_ZlocPf_lift_pt
-- name    : LateralTheory.CohomologicalPurity.ZlocPf.lift_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:36.457402+00:00
-- url     : https://prove2.me/theorems/462c5718-ddee-560a-b6b4-dd9198477d3f
-- title:
--   Zloc Pf: lift pt
-- statement:
--   The Zloc Pf construction uses the lift pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L61-L67

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf

theorem LateralTheory.CohomologicalPurity.ZlocPf.lift_pt {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) (y : W.toScheme) (hy : W.ι y ∈ V) :
    y ∈ Set.range (X.homOfLE h) := by sorry
