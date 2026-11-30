-- Prove2me | solution 1 for GlobalTheory.RegToResolution.volume_param_preimage_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:00.050152+00:00
-- url     : https://prove2.me/submissions/ce4eeb34-15ba-4342-ad3f-66d2352f255e

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Theorems.hex_30.hex_2d.Thm_GlobalTheory_TruncCoord_truncCoord_padZero
import Theorems.hex_41.hex_eb.Thm_GlobalTheory_TruncCoord_padZero_truncCoord
import Theorems.hex_8d.hex_fc.Thm_GlobalTheory_RegToResolution_padZero_contDiff
import Theorems.hex_68.hex_81.Thm_GlobalTheory_RegToResolution_padZero_analyticAt
import Theorems.hex_2a.hex_93.Thm_ReciprocityTheory_AnForm_volume_eq_zero_of_locally_in_analytic_zero_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RegToResolution
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    (Z : Set X) (n : ℕ) (ψ : OpenPartialHomeomorph X (Fin d → ℂ)) (S : Set X)
    (hψ : IsStraightening A Z n ψ) (hS : A.IsAnalyticSubset S) (hdense : Z ⊆ closure (Z \ S)) :
    volume {z : Fin n → ℂ | padZero n d z ∈ ψ.target ∧ param n ψ z ∈ S} = 0 := by
  have hpc : Continuous (padZero n d) := (padZero_contDiff n d).continuous
  apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
  rintro z ⟨hzt, hzS⟩
  set x := param n ψ z with hx
  have hxs : x ∈ ψ.source := ψ.map_target hzt
  obtain ⟨W, hWo, hxW, r, f, hf, hSW⟩ := hS x
  obtain ⟨k, hk⟩ := A.cover x
  set U := padZero n d ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' (W ∩ (A.chart k).source)) with hU
  have hUo : IsOpen U := (ψ.isOpen_inter_preimage_symm (hWo.inter (A.chart k).open_source)).preimage hpc
  have hzU : z ∈ U := ⟨hzt, hxW, hk⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo z hzU

  have han : ∀ i, AnalyticOnNhd ℂ (fun z' => f i (param n ψ z')) (Metric.ball z ε) := by
    intro i z' hz'
    have hz'U := hball hz'
    have hp : param n ψ z' ∈ (A.chart k).source := hz'U.2.2
    have h1 : AnalyticAt ℂ (f i ∘ (A.chart k).symm) (((A.chart k ∘ ψ.symm) ∘ padZero n d) z') :=
      hf i k _ ⟨(A.chart k).map_source hp, by
        show (A.chart k).symm (A.chart k (param n ψ z')) ∈ W
        rw [(A.chart k).left_inv hp]; exact hz'U.2.1⟩
    have h2 : AnalyticAt ℂ (A.chart k ∘ ψ.symm) (padZero n d z') :=
      (hψ.2.1 k).2 _ ⟨hz'U.1, hz'U.2.2⟩
    have h3 : AnalyticAt ℂ ((f i ∘ (A.chart k).symm) ∘ (A.chart k ∘ ψ.symm) ∘ padZero n d) z' :=
      h1.comp (h2.comp (padZero_analyticAt n d z'))
    refine h3.congr ?_
    filter_upwards [hUo.mem_nhds hz'U] with z'' hz''
    simp only [Function.comp_apply, param, (A.chart k).left_inv hz''.2.2]

  have hex : ∃ i, ∃ w ∈ Metric.ball z ε, f i (param n ψ w) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    set O := ψ.source ∩ ψ ⁻¹' (truncCoord n d ⁻¹' Metric.ball z ε) with hO
    have hOo : IsOpen O := ψ.isOpen_inter_preimage
      (Metric.isOpen_ball.preimage (truncCoord n d).continuous)
    have hψx : ψ x = padZero n d z := ψ.right_inv hzt
    have hxO : x ∈ O := ⟨hxs, by
      simp only [Set.mem_preimage, hψx, truncCoord_padZero hψ.1]; exact Metric.mem_ball_self hε⟩
    have hxZ : x ∈ Z := by
      have : x ∈ {y ∈ ψ.source | ∀ k : Fin d, n ≤ (k : ℕ) → ψ y k = 0} := by
        refine ⟨hxs, fun k hk' => ?_⟩
        rw [hψx]; simp [padZero, not_lt.2 hk']
      rw [← hψ.2.2] at this
      exact this.1
    obtain ⟨y, hyO, hyZ, hyS⟩ := mem_closure_iff.1 (hdense hxZ) O hOo hxO
    have hyt : ∀ k : Fin d, n ≤ (k : ℕ) → ψ y k = 0 := by
      have : y ∈ Z ∩ ψ.source := ⟨hyZ, hyO.1⟩
      rw [hψ.2.2] at this
      exact this.2
    set w := truncCoord n d (ψ y) with hw
    have hwb : w ∈ Metric.ball z ε := hyO.2
    have hpw : param n ψ w = y := by
      simp only [param, hw, padZero_truncCoord _ hyt, ψ.left_inv hyO.1]
    have hyW : y ∈ W := by rw [← hpw]; exact (hball hwb).2.1
    have : y ∈ S ∩ W := by
      rw [hSW]
      exact ⟨hyW, fun i => by rw [← hpw]; exact hcon i w hwb⟩
    exact hyS this.1
  obtain ⟨i, w, hwb, hne⟩ := hex
  refine ⟨Metric.ball z ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    (convex_ball z ε).isPreconnected, fun z' => f i (param n ψ z'), han i, ⟨w, hwb, hne⟩, ?_⟩
  rintro z' ⟨⟨-, hz'S⟩, hz'b⟩
  have : param n ψ z' ∈ S ∩ W := ⟨hz'S, (hball hz'b).2.1⟩
  rw [hSW] at this
  exact this.2 i
end GlobalTheory.RegToResolution
