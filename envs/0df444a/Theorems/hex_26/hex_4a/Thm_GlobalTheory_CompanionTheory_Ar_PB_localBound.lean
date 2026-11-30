-- Prove2me | Theorems.hex_26.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_localBound
-- name    : GlobalTheory.CompanionTheory.Ar.PB.localBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:11:14.72369+00:00
-- url     : https://prove2.me/theorems/264aeef5-077f-4536-8f78-46002f0f3f8a
-- title:
--   PB: local Bound
-- statement:
--   The PB construction uses the local Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularPotentialLogGrowthPsh.lean#L87-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularPotentialLogGrowthPsh.lean#L87-L307

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_3e.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.localBound {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) {nb : ℕ} (m : Fin nb → ℕ) (W : Fin nb → Set X) (hL : IsPotential A L)
    (hS : IsSection A L s) (hSNC : IsSNC A L s m W) (hn : ∀ y, logNormSec L s y ≤ 0)
    (th : LocPot X) (u : X → ℝ) (C₁ : ℝ) (hth : IsPotential A th) (hu : A.SmoothOn (bdry s)ᶜ u)
    (hpsh : IsPshOn A (bdry s)ᶜ (th + LocPot.ofFun u))
    (hC : ∀ y ∉ bdry s, |u y| ≤ C₁ * Real.log (rW L s y)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ B : ℝ, ∀ y ∈ V, y ∉ bdry s → u y ≤ B := by sorry
