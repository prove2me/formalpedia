-- Prove2me | Theorems.hex_36.hex_d6.Thm_GlobalTheory_ThK_Dbl_Herm_ode_zero
-- name    : GlobalTheory.ThK.Dbl.Herm.ode_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:40:57.797811+00:00
-- url     : https://prove2.me/theorems/36d694a9-294e-54d0-bb76-fcc1a3a929ab
-- title:
--   Herm: ode zero
-- statement:
--   The Herm construction uses the ode zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermRank.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermRank.lean#L14-L23

import Definitions.hex_6f.hex_ba.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RankPolData
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Cardinal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele Dense
open GlobalTheory.ThK.Dbl.Herm

theorem GlobalTheory.ThK.Dbl.Herm.ode_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : SchwartzMap V ℂ) (h0 : f 0 = 0) (x : V) (c : ℂ)
    (h : ∀ t : ℝ, fderiv ℝ f (t • x) x = t * c * f (t • x)) : f x = 0 := by sorry
