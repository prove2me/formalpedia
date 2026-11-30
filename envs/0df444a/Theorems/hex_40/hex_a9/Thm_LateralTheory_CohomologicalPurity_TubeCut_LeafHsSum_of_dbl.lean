-- Prove2me | Theorems.hex_40.hex_a9.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHsSum_of_dbl
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum_of_dbl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:13.669774+00:00
-- url     : https://prove2.me/theorems/40a92286-5de7-5899-ba4a-3a04e0181646
-- title:
--   Tube Cut: Leaf Hs Sum of dbl
-- statement:
--   The Tube Cut construction uses the Leaf Hs Sum of dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L78-L104

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum_of_dbl (hS : LeafSum) (hD : LeafDblSum) (hd : LeafDiscSumH) : LeafHsSum := by sorry
