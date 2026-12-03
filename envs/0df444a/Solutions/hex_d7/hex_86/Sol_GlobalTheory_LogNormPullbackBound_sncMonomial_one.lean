-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.sncMonomial_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:28:11.488746+00:00
-- url     : https://prove2.me/submissions/d61575fc-4dff-4f49-802a-febc1fc9dbc1

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution {r : ℕ} (σ : Fin r → Option (Fin n)) (m : Fin r → ℕ) :
    sncMonomial σ m (fun _ => 1) = 1 := by
  unfold sncMonomial
  refine Finset.prod_eq_one fun k _ => ?_
  rcases σ k with _ | i <;> simp
end GlobalTheory.LogNormPullbackBound
