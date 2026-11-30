-- Prove2me | Theorems.hex_22.hex_32.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_gmU_surj
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.gmU_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:17.383618+00:00
-- url     : https://prove2.me/theorems/22324f38-b6e5-50fc-a1d6-d175ecdae834
-- title:
--   Chart: gm U surj
-- statement:
--   The Chart construction uses the gm U surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWGmPf.lean#L32-L38

import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_6c.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWGmPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.gmU_surj (X : Scheme.{0}) : Surjective (prod.fst : X ⨯ Gm ⟶ X) := by sorry
