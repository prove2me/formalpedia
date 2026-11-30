-- Prove2me | Theorems.hex_30.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_pshPull
-- name    : GlobalTheory.CompanionTheory.Ar.PB.pshPull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:11:02.164343+00:00
-- url     : https://prove2.me/theorems/3068b23a-08b2-50f4-9d4c-885a6f790baf
-- title:
--   PB: psh Pull
-- statement:
--   The PB construction uses the psh Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularPotentialLogGrowthPsh.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularPotentialLogGrowthPsh.lean#L18-L62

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

theorem GlobalTheory.CompanionTheory.Ar.PB.pshPull {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ) {O : Set X} (hO : IsOpen O)
    {f : X → ℝ} (hf : A.SmoothOn O f)
    (hl : ∀ j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' O, ∀ w : Fin e → ℂ,
      0 ≤ levi (f ∘ (A.chart j).symm) y w)
    (a : Fin e → ℂ) (c : ℂ) {V : Set (Fin e → ℂ)} (hV : IsOpen V)
    (hVT : ∀ z ∈ V, a + c • z ∈ ψ.target ∧ ψ.symm (a + c • z) ∈ O) :
    ContinuousOn (fun z => f (ψ.symm (a + c • z))) V ∧
      ReciprocityTheory.AnForm.A.IsPsh V (fun z => f (ψ.symm (a + c • z))) := by sorry
