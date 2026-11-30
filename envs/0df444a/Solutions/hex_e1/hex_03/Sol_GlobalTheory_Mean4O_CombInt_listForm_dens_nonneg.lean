-- Prove2me | solution 1 for GlobalTheory.Mean4O.CombInt.listForm_dens_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:40:27.976015+00:00
-- url     : https://prove2.me/submissions/863cbeb7-28e2-4a83-aa01-465cff48ac07

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Theorems.hex_4a.hex_80.Thm_GlobalTheory_Mean4O_CombInt_listForm_contDiffAt
import Theorems.hex_e7.hex_12.Thm_ReciprocityTheory_AnForm_A_maDens_nonneg_of_posSemidef
import Theorems.hex_df.hex_55.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombInt
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {Z : Set X} {r : X → ℝ} {Om : LocPot X}
namespace GlobalTheory.Mean4O.CombInt
theorem _root_.solution (hZ : IsClosed Z) {K : ℝ} {T : Fin e → LocPot X} (hT : ∀ i, ListForm A Z r Om K (T i))
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hyZ : (A.chart j).symm y ∉ Z) :
    0 ≤ locDens A T j y := by
  unfold locDens
  refine ReciprocityTheory.AnForm.A.maDens_nonneg_of_posSemidef _ _ fun k => ?_
  refine hessC_posSemidef _ _ (listForm_contDiffAt hZ (hT k) j hy hyZ) fun w => ?_
  obtain ⟨θ, u, -, -, -, -, -, -, -, h⟩ := hT k
  exact h j y hy hyZ w
end GlobalTheory.Mean4O.CombInt
