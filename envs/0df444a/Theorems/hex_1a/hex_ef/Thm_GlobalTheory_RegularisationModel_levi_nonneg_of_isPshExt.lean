-- Prove2me | Theorems.hex_1a.hex_ef.Thm_GlobalTheory_RegularisationModel_levi_nonneg_of_isPshExt
-- name    : GlobalTheory.RegularisationModel.levi_nonneg_of_isPshExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:13:11.215412+00:00
-- url     : https://prove2.me/theorems/1aefb554-e8d9-53d0-9b34-224cc72eb3e5
-- title:
--   Regularisation Model: levi nonneg of is Psh Ext
-- statement:
--   The Regularisation Model construction uses the levi nonneg of is Psh Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L49-L55

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_34.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviNonnegOfIsPshExt_b6f40d586e7d0cd9
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {d : ℕ} {U U' : Set (Fin d → ℂ)} {u u' : (Fin d → ℂ) → ℝ}

theorem GlobalTheory.RegularisationModel.levi_nonneg_of_isPshExt (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (h : IsPshExt U fun z => (u z : EReal))
    {z : Fin d → ℂ} (hz : z ∈ U) (w : Fin d → ℂ) : 0 ≤ ReciprocityTheory.AnForm.levi u z w := by sorry
