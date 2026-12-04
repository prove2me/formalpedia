-- Prove2me | Theorems.hex_2f.hex_1c.Thm_GlobalTheory_BignessCompare_wsmul_add_one
-- name    : GlobalTheory.BignessCompare.wsmul_add_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:14.178079+00:00
-- url     : https://prove2.me/theorems/2f1cde1b-be84-5efd-bda5-9e07cce0be89
-- title:
--   Bigness Compare: wsmul add one
-- statement:
--   The Bigness Compare construction uses the wsmul add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosLowerBoundSections.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosLowerBoundSections.lean#L54-L55

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
variable {D : D7} {j : ℕ}

theorem GlobalTheory.BignessCompare.wsmul_add_one (e : ℕ) (w : WeightFamilies.Wt D j) : wadd (wsmul e w) w = wsmul (e + 1) w := by sorry
