-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.mem_closure_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:32.638713+00:00
-- url     : https://prove2.me/submissions/02e41d4f-dc05-4ac4-813c-9f5527b6507c

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (S : Finset (Fin D)) {R : ℝ} {y : Fin D → ℂ} (hy : y ∈ ball (0 : Fin D → ℂ) R) :
    y ∈ closure (ball (0 : Fin D → ℂ) R \ coordDiv S) := by
  classical
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hyR : ‖y‖ < R := by simpa using hy
  set m := min ε (R - ‖y‖) with hm
  have hm0 : 0 < m := lt_min hε (by linarith)
  have hfin : {t : ℝ | ∃ i, y i + (t : ℂ) = 0}.Finite := by
    have hsub : {t : ℝ | ∃ i, y i + (t : ℂ) = 0} ⊆ Set.range (fun i => -(y i).re) := by
      rintro t ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have := congrArg Complex.re hi
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      show -(y i).re = t
      linarith
    exact (Set.finite_range _).subset hsub
  obtain ⟨t, ⟨ht0, htm⟩, htbad⟩ := ((Set.Ioo_infinite hm0).diff hfin).nonempty
  have hc : ‖fun _ : Fin D => (t : ℂ)‖ ≤ t :=
    (pi_norm_le_iff_of_nonneg ht0.le).mpr fun i => by simp [abs_of_pos ht0]
  refine ⟨y + fun _ => (t : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_zero_right]
    have := min_le_right ε (R - ‖y‖)
    calc ‖y + fun _ => (t : ℂ)‖ ≤ ‖y‖ + ‖fun _ : Fin D => (t : ℂ)‖ := norm_add_le _ _
      _ < R := by linarith
  · rintro ⟨i, -, hi⟩
    exact htbad ⟨i, by simpa using hi⟩
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    have := min_le_left ε (R - ‖y‖)
    linarith
end ReciprocityTheory.AnForm.P.RegularChartScaling
