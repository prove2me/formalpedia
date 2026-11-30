-- Prove2me | Theorems.hex_22.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_locDens_sumPot_expand
-- name    : GlobalTheory.CompanionTheory.Ar.PB.locDens_sumPot_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:02:25.518891+00:00
-- url     : https://prove2.me/theorems/22a757b4-1ece-5a4d-a059-3bf04aaf1903
-- title:
--   PB: loc Dens sum Pot expand
-- statement:
--   The PB construction uses the loc Dens sum Pot expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansion.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansion.lean#L39-L59

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.locDens_sumPot_expand {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {σ : Type} [Fintype σ] (P : σ → LocPot X) (c : Fin e → σ → ℝ) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (hC : ∀ a, IsTwiceDifferentiableAt A (P a) ((A.chart j).symm y)) :
    locDens A (fun i => sumPot (c i) P) j y =
      ∑ w : Fin e → σ, (∏ i, c i (w i)) * locDens A (fun i => P (w i)) j y := by sorry
