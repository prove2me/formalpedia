-- Prove2me | solution 1 for GlobalTheory.Mean4O.CombInt.aemeasurable_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:44.5466+00:00
-- url     : https://prove2.me/submissions/2ede1760-56cd-4d59-a3f9-291f7300dc92

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Theorems.hex_e4.hex_f1.Thm_GlobalTheory_Mean4O_CombInt_ae_notMem
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
theorem _root_.solution (hb : IsBd A Z r Om) (j : Fin A.n) :
    AEMeasurable (fun y => r ((A.chart j).symm y)) (volume.restrict (A.chart j).target) := by
  have hU := ((A.chart j).isOpen_inter_preimage_symm hb.1.isOpen_compl).measurableSet
  have h1 : AEMeasurable (r ∘ (A.chart j).symm)
      (volume.restrict ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ)) :=
    (hb.2.2.2.2.1 j).continuousOn.aemeasurable hU
  have h2 : (volume.restrict (A.chart j).target).restrict ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) =
      volume.restrict (A.chart j).target :=
    Measure.restrict_eq_self_of_ae_mem (ae_notMem hb j)
  rw [Measure.restrict_restrict hU, Set.inter_eq_left.2 Set.inter_subset_left] at h2
  rw [← h2]
  exact h1
end GlobalTheory.Mean4O.CombInt
