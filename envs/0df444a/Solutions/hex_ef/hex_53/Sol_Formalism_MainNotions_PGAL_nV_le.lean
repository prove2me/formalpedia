-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.nV_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:35:25.231045+00:00
-- url     : https://prove2.me/submissions/186c7112-c1b3-47f2-a947-98be5438e0cd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
namespace Formalism.MainNotions.PGAL
theorem _root_.solution (R : Ranks) : R.nV ≤ R.N R.m := by
  unfold Ranks.nV Ranks.N Ranks.r
  have h1 : R.t ≤ R.m * R.t := Nat.le_mul_of_pos_left _ (by have := R.two_le_m; omega)
  have h2 : R.m * (R.t + 1) = R.m * R.t + R.m := by ring
  have := R.two_le_m
  omega
end Formalism.MainNotions.PGAL
