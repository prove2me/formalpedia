-- Prove2me | Theorems.hex_05.hex_75.Thm_Formalism_MainNotions_PGAL_log_singular_value_bound_scaled
-- name    : Formalism.MainNotions.PGAL.log_singular_value_bound_scaled
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:18.666912+00:00
-- url     : https://prove2.me/theorems/0575e096-39bb-5c2e-bed6-a82dd5d264c3
-- title:
--   PGAL: log singular value bound scaled
-- statement:
--   The PGAL construction uses the log singular value bound scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L524-L544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L524-L544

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
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)

theorem Formalism.MainNotions.PGAL.log_singular_value_bound_scaled (C K : ℝ) (hm : RealPlaceHeightSumNonneg D) (hD : LogEigenvalueDeviation D L Z Y C) (hC : 0 ≤ C) (h0 : 0 ≤ InnerProductFormulaField.Lp D L)
    (hK : InnerProductFormulaField.Lp D L ≤ K * L.La) (hN : D.R.nV ≤ D.R.N D.R.m) : LogEigenvalueLowerBound D L Z Y (C * K) := by sorry
