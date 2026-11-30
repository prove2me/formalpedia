-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_limit.sum_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:59:22.524447+00:00
-- url     : https://prove2.me/submissions/28a9d8f3-1dfe-4e34-a494-2fe2d9435d36

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_5a.hex_3b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnLogNormSec
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_f6.hex_3c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqLimit
import Theorems.hex_c2.hex_99.Thm_PositivityTheory_Xgp_sq_limit_member_unif
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_limit
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.sq_limit
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {ι : Type} [Fintype ι]
    (ph : ι → X → ℝ) (phT : ι → ℝ → X → ℝ) (c : ι → ℝ) (cst : ℝ)
    (hC2 : ∀ i, ∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, IsCompact K →
      TendstoUniformlyOn (fun t => phT i t ∘ (A.chart j).symm) (ph i ∘ (A.chart j).symm) (𝓝[>] 0) K)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    TendstoLocallyUniformlyOn
      (fun t x => if 0 < t ∧ t ≤ t₀ then cst + ∑ i, c i * phT i t x else cst + ∑ i, c i * ph i x)
      (fun x => cst + ∑ i, c i * ph i x) (𝓝[>] 0) U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hM0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ : 0 < ε / (∑ i, |c i| + 1) := div_pos hε (by linarith)
  choose V hV hev using fun i => member_unif A hU (hC2 i) hx hδ
  refine ⟨⋂ i, V i, mem_nhdsWithin_of_mem_nhds (Filter.iInter_mem.2 hV), ?_⟩
  filter_upwards [Filter.eventually_all.2 hev, Ioc_mem_nhdsGT ht₀] with t ht htt y hy
  rw [if_pos ⟨htt.1, htt.2⟩, Real.dist_eq]
  have hy' : ∀ i, y ∈ V i := Set.mem_iInter.1 hy
  have e1 : cst + ∑ i, c i * ph i y - (cst + ∑ i, c i * phT i t y) = ∑ i, c i * (ph i y - phT i t y) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  calc |∑ i, c i * (ph i y - phT i t y)| ≤ ∑ i, |c i * (ph i y - phT i t y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * (ε / (∑ i, |c i| + 1)) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact (ht i y (hy' i)).le) (abs_nonneg _)
    _ = (∑ i, |c i|) * (ε / (∑ i, |c i| + 1)) := by rw [Finset.sum_mul]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
end PositivityTheory.Xgp.sq_limit
