-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitA.pr_add_left
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T09:07:15.604712+00:00
-- url     : https://prove2.me/submissions/e8d88bfe-b170-4f45-a6ec-978ffa69937b

import Mathlib
import Definitions.hex_be.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeA
import Theorems.hex_f6.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_UnitA_pr_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitA
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] (μ : Measure G)
variable {μ}
namespace ReciprocityTheory.ChartRestriction.DS.UnitA
theorem _root_.solution {a a₁ b : G → ℂ} (ha : MemLp a 2 μ) (ha₁ : MemLp a₁ 2 μ) (hb : MemLp b 2 μ) :
    pr μ (a + a₁) b = pr μ a b + pr μ a₁ b := by
  unfold pr
  rw [← integral_add (pr_int ha hb) (pr_int ha₁ hb)]
  congr 1
  funext x
  simp only [Pi.add_apply, star_add, add_mul]
end ReciprocityTheory.ChartRestriction.DS.UnitA
