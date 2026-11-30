-- Prove2me | Theorems.hex_15.hex_2a.Thm_GlobalTheory_SplitConst_PB_pow
-- name    : GlobalTheory.SplitConst.PB.pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:07:26.516144+00:00
-- url     : https://prove2.me/theorems/152a8809-c20f-57c1-aa66-a5d7d4c430e5
-- title:
--   PB: pow
-- statement:
--   The PB construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsBoundedByPowerOfAtLeastTwoInvD4ep0.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsBoundedByPowerOfAtLeastTwoInvD4ep0.lean#L32-L35

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.SplitConst
variable {X a b : ℝ} {i j : ℕ}

theorem GlobalTheory.SplitConst.PB.pow (h : PB X i a) (n : ℕ) : PB X (i * n) (a ^ n) := by sorry
