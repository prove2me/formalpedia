-- Prove2me | Theorems.hex_05.hex_f1.Thm_MainStatements_Hodge_Pf_stalkdim
-- name    : MainStatements.Hodge.Pf.stalkdim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:11:31.787836+00:00
-- url     : https://prove2.me/theorems/05f1a8b3-d769-584c-b5b3-8a50a730beb8
-- title:
--   Pf: stalkdim
-- statement:
--   The Pf construction uses the stalkdim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/AbelianDeRham/ClosedPoints/IsClosedPoint.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/AbelianDeRham/ClosedPoints/IsClosedPoint.lean#L22-L37

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkOfSmoothLocal
import Definitions.hex_ed.hex_88.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_ClosedPoints_IsClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge

theorem MainStatements.Hodge.Pf.stalkdim : StalkDimSt := by sorry
