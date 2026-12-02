-- Prove2me | Theorems.hex_2e.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_term_eq_3cf9dfcfebac
-- name    : P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_term_eq_3cf9dfcfebac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:49.036302+00:00
-- url     : https://prove2.me/theorems/2ef5214f-8509-5831-8f19-6c8367216408
-- title:
--   P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum term eq 3cf9dfcfebac: P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum term eq 3cf9dfcfebac
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum term eq 3cf9dfcfebac construction uses the P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum term eq 3cf9dfcfebac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L189-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L189-L277

import Mathlib
import Definitions.hex_b9.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSegreChartFibreSum
import Definitions.hex_40.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartZeroSet
import Definitions.hex_51.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartProjFinite
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
import Theorems.hex_e8.hex_83.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_term_eq_ead537038306

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsMultiHomogIdeal IsMultiHomog
  IsSheet IsSectionOn sheetDensity pot segre mcPts bsmul logNorm)
open ComplexSets
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_term_eq_3cf9dfcfebac {e m : ℕ} {P : Ideal (MRing ι)} {σ : Fin m ≃ ((k : K) → ι k)} {i : (k : K) → ι k}
    {L : Fin e → HermLine ι} {g : ((Σ k, ι k) → ℂ) → ℝ}
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (hMH : IsMultiHomogIdeal P) (hPp : P.IsPrime) (hL : ∀ j, IsSmoothHerm (L j)) (hg : IsDegZeroSmooth g)
    (hΨ0 : ∀ w, Ψ w 0 = w i)
    (hsub : ∀ J ∈ segreChartComponents P σ i, zeroSet J ⊆ segreChartSet P σ i)
    (hcov : ∀ x ∈ segreChartSet P σ i, ∃ J ∈ segreChartComponents P σ i, x ∈ zeroSet J)
    {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : J ∈ segreChartComponents P σ i)
    {y : Fin e → ℂ} {x : Fin m → ℂ} (hx : x ∈ ComplexSets.fibre J (chartProjMatrix σ Ψ) y)
    (hsep : ∀ J' ∈ segreChartComponents P σ i, J' ≠ J → x ∉ zeroSet J')
    (hsh : ∃ s, IsSheetAt J (chartProjMatrix σ Ψ) x s) :
    chartWeight σ i g x * ReciprocityTheory.AnForm.maDens (fun k => chartPot σ i L k ∘ hsh.choose) y =
      sheetDensity P Ψ (pot L) g y (fun i' => x (σ.symm i')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSegreChartFibreSum».«term_eq» := P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_term_eq_3cf9dfcfebac
