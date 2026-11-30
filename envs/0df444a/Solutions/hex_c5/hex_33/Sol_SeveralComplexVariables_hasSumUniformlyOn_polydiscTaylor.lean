-- Prove2me | solution 1 for SeveralComplexVariables.hasSumUniformlyOn_polydiscTaylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:25:14.373714+00:00
-- url     : https://prove2.me/submissions/25630b88-424d-41e4-9c22-418fed169b22

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_66.hex_9d.Thm_SeveralComplexVariables_hasSum_polydiscTaylor
public import Theorems.hex_0e.hex_5c.Thm_SeveralComplexVariables_norm_polydiscTaylor_term_le
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.count_multiIndexList
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hs : ∀ i, 0 ≤ s i) (hsR : ∀ i, s i < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSumUniformlyOn
      (fun (m : Fin d → ℕ) h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (fun h => f (c + h)) (closedPolydiscWithRadii 0 s) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans
    (hM c (mem_closedPolydiscWithRadii.mpr (by simpa using fun i => (hR i).le)))
  have hq : ∀ i, ‖s i / R i‖ < 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hs i) (hR i).le), div_lt_one (hR i)]
    exact hsR i
  have ha := (hasSum_pi_geometric (fun i => s i / R i) hq).summable.mul_left M
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  refine (tendstoUniformlyOn_tsum ha (fun m h hh =>
    norm_polydiscTaylor_term_le hR hM0 hM
      (fun i => by simpa using mem_closedPolydiscWithRadii.mp hh i) m)).congr_right ?_
  intro h hh
  exact (hasSum_polydiscTaylor hR (fun i =>
    (show ‖h i‖ ≤ s i by simpa using mem_closedPolydiscWithRadii.mp hh i).trans_lt (hsR i))
    hfc hfa hM).tsum_eq
end SeveralComplexVariables
