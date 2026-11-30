-- Prove2me | Theorems.hex_0f.hex_99.Thm_PositivityTheory_RgHe3_second_moment_of_bounds
-- name    : PositivityTheory.RgHe3.second_moment_of_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:34:02.864739+00:00
-- url     : https://prove2.me/theorems/0f99bb53-7f61-55b9-aed8-24802416d728
-- title:
--   Rg He3: second moment of bounds
-- statement:
--   The Rg He3 construction uses the second moment of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L66-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L66-L197

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_8b.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_TraceSingleMoments_SecondMomentOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
set_option maxHeartbeats 1600000
open Mom2Aux

theorem PositivityTheory.RgHe3.second_moment_of_bounds : RootBd → MatBd → AdEq → Mom2 := by sorry
