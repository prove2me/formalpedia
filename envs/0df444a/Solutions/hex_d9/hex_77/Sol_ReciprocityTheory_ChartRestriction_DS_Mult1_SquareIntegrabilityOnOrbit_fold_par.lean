-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.fold_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:06.558067+00:00
-- url     : https://prove2.me/submissions/a5eb168d-993d-4306-ac61-a1490b88be75

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Theorems.hex_3f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_measurable_rmul_mt
import Theorems.hex_76.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_sP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
theorem _root_.solution (D : RealPlaceData k r Wp Wp) {ν : Measure (Mt k r)} (hν : Formalism.MainNotions.S.IsQuotMeas D.μG (muS D) ν)
    (f : Mt k r → ℝ≥0∞) (hf : Measurable f) : ∫⁻ x, f x ∂D.μG = ∫⁻ x, orbL D f x ∂ν := by
  rw [hν f hf]
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun s : Mt k r => f (fun i j => (Matrix.of s * Matrix.of x) i j)) :=
    hf.comp (measurable_rmul_mt (Matrix.of x))
  exact lintegral_map hm measurable_sP
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
