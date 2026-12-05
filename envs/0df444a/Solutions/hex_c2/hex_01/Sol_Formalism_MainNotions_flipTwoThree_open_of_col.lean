-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.open_of_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:32.981943+00:00
-- url     : https://prove2.me/submissions/765485d1-39ff-4e95-b9b4-61d3e305a3f1

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_cf.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_all
import Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_flipTwoThree_hookBound_holds
import Theorems.hex_7d.hex_e4.Thm_Formalism_MainNotions_flipTwoThree_msCount_holds
import Theorems.hex_ac.hex_d1.Thm_Formalism_MainNotions_flipTwoThree_slopeLowerOpen_of_std_hook
import Theorems.hex_9f.hex_72.Thm_Formalism_MainNotions_flipTwoThree_slope_bound_of_max_slope
import Theorems.hex_de.hex_04.Thm_Formalism_MainNotions_flipTwoThree_stdSlopeLow_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions
theorem solution (D : D7) (h1 : ColSlopeEq D) (h2 : SlopeMaxGiven D) : Open D 90 4 := by
  exact ⟨msCount_holds D, Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_all D, slopeLowerOpen_of_std_hook stdSlopeLow_holds hookBound_holds D h1,
    slope_bound_of_max_slope hookBound_holds D h2⟩
