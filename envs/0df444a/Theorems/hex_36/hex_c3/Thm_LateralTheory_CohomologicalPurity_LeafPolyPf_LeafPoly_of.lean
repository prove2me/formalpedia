-- Prove2me | Theorems.hex_36.hex_c3.Thm_LateralTheory_CohomologicalPurity_LeafPolyPf_LeafPoly_of
-- name    : LateralTheory.CohomologicalPurity.LeafPolyPf.LeafPoly_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:32:55.44698+00:00
-- url     : https://prove2.me/theorems/36c3a982-97da-5ce1-9f73-72bbb90e0459
-- title:
--   Leaf Poly Pf: Leaf Poly of
-- statement:
--   The Leaf Poly Pf construction uses the Leaf Poly of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPolyPf.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPolyPf.lean#L127-L127

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPolyPf

theorem LateralTheory.CohomologicalPurity.LeafPolyPf.LeafPoly_of : LateralTheory.CohomologicalPurity.ChartCut.LeafPoly := by sorry
