-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_grad_atlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:45.640128+00:00
-- url     : https://prove2.me/submissions/1aaabff4-56b6-40e8-9b8e-889f4a6de46d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas
import Theorems.hex_5b.hex_e0.Thm_PositivityTheory_Xgp_c_grad_atlas_local_bd
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open PositivityTheory.Xgp.c_grad_atlas
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (B : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) → IsAdaptedAtlas A B L s → ∀ ph : X → ℝ, A.SmoothOn (bdry s)ᶜ ph → (∀ x, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (V : Set X) (c : ℝ), IsCompatChart A ψ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ ψ.source ∧ ∀ x' ∈ V, x' ∉ bdry s → ‖fderiv ℝ (ph ∘ ψ.symm) (ψ x')‖ ≤ c * rW L s x' ^ c * Real.exp (rW L s x' / 2)) → ∃ C₅, ∀ C, C₅ ≤ C → IsGradBound B L s ph C := by
  intro e X _ _ _ A B L s nb m W hpot hsec hsnc hn had ph hph hloc
  have hj : ∀ j : Fin B.n, ∃ D : ℝ, ∀ y ∈ Metric.closedBall (0 : Fin e → ℂ) (3 / 2), ∀ C, D ≤ C →
      (B.chart j).symm y ∉ bdry s →
      ‖fderiv ℝ (ph ∘ (B.chart j).symm) y‖ ≤
        C * rW L s ((B.chart j).symm y) ^ C * Real.exp (rW L s ((B.chart j).symm y) / 2) := by
    intro j
    have hl : ∀ y ∈ Metric.closedBall (0 : Fin e → ℂ) (3 / 2), ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ C, D ≤ C →
        (B.chart j).symm z ∉ bdry s →
        ‖fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤
          C * rW L s ((B.chart j).symm z) ^ C * Real.exp (rW L s ((B.chart j).symm z) / 2) := by
      intro y hy
      have hyt : y ∈ (B.chart j).target :=
        had.2.1 j (Metric.closedBall_subset_closedBall (by norm_num) hy)
      obtain ⟨ψ, V, c, hψ, hV, hxV, hVs, hb⟩ := hloc ((B.chart j).symm y)
      exact local_bd A B L s hsec hn had.1 ph hph j y hyt ψ V c hψ hV hxV hVs hb
    choose! D hD using hl
    obtain ⟨t, -, hcov⟩ := (isCompact_closedBall (0 : Fin e → ℂ) (3 / 2)).elim_nhds_subcover
      (fun y => {z | ∀ C, D y ≤ C → (B.chart j).symm z ∉ bdry s →
        ‖fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤
          C * rW L s ((B.chart j).symm z) ^ C * Real.exp (rW L s ((B.chart j).symm z) / 2)})
      (fun y hy => hD y hy)
    refine ⟨∑ y ∈ t, |D y|, ?_⟩
    intro z hz C hC hzb
    obtain ⟨y, hyt, hzU⟩ := Set.mem_iUnion₂.1 (hcov hz)
    have h1 : D y ≤ ∑ y ∈ t, |D y| :=
      le_trans (le_abs_self _) (Finset.single_le_sum (f := fun y => |D y|) (fun i _ => abs_nonneg _) hyt)
    exact hzU C (le_trans h1 hC) hzb
  choose Dj hDj using hj
  refine ⟨∑ j, |Dj j|, ?_⟩
  intro C hC j y hy hyb
  have h1 : Dj j ≤ ∑ j, |Dj j| :=
    le_trans (le_abs_self _) (Finset.single_le_sum (f := fun j => |Dj j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
  exact hDj j y (Metric.ball_subset_closedBall hy) C (le_trans h1 hC) hyb
end PositivityTheory.Xgp
