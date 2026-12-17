-- Prove2me | Theorems.hex_04.hex_b3.Thm_GlobalTheory_RegularisationModel_trunc_logAbs
-- name    : GlobalTheory.RegularisationModel.trunc_logAbs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:42.883334+00:00
-- url     : https://prove2.me/theorems/04b310b5-14ab-5808-b57e-5045725afde9
-- title:
--   Regularisation Model: trunc log Abs
-- statement:
--   The Regularisation Model construction uses the trunc log Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L187-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L187-L195

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_34.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviNonnegOfIsPshExt_b6f40d586e7d0cd9
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.Published
open ReciprocityTheory.AnForm.A (IsPsh IsLeviPsh isPsh_iff_isLeviPsh_thm isPsh_sup_thm)
open scoped ContDiff
open GlobalTheory GlobalTheory.RegularisationModel

theorem GlobalTheory.RegularisationModel.trunc_logAbs (κ : ℝ) (z : Fin 1 → ℂ) :
    (max (logAbs z) ((-κ : ℝ) : EReal)).toReal = Real.log (max ‖z 0‖ (Real.exp (-κ))) := by sorry
