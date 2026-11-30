-- Prove2me | Theorems.hex_01.hex_00.Thm_GlobalTheory_GaussMean_Trunc_prodFun_exp
-- name    : GlobalTheory.GaussMean.Trunc.prodFun_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:49:37.886862+00:00
-- url     : https://prove2.me/theorems/0100fdff-2c69-400b-9e6e-1218c124a814
-- title:
--   Trunc: prod Fun exp
-- statement:
--   The Trunc construction uses the prod Fun exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L19-L20

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density

theorem GlobalTheory.GaussMean.Trunc.prodFun_exp {n : ℕ} (y : Fin n → ℂ) : prodFun (fun r => Real.exp (-r)) y = gauss y := by sorry
