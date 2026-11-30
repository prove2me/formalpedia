-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.Den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:53.92314+00:00
-- url     : https://prove2.me/submissions/743da4c3-53cf-4ced-9541-2c0fc0bb028b

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_2f.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mulS_mem
import Theorems.hex_14.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intRho
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf
import Theorems.hex_9d.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_nonneg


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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {x : Mat k r} (hx : x ∈ GV k r) : 0 < Den D x := by
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  unfold Den
  rw [integral_pos_iff_support_of_nonneg_ae (f := fun q => rho (x * sP q))
    (Filter.Eventually.of_forall fun q => Real.rpow_nonneg (ConjugateNormInequalities.gN_nonneg _) _) (intRho D H hx)]
  have hsub : SS D.z ⊆ Function.support (fun q => rho (x * sP q)) := fun q hq =>
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (H.gl k r _ (mulS_mem D H hx hq))) _).ne'
  have hne : (D.μW.prod D.μN) Set.univ ≠ 0 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_univ_ne_zero.2 D.haarW.ne_zero) (Measure.measure_univ_ne_zero.2 D.haarN.ne_zero)
  have hc0 : (D.μW.prod D.μN) (SS D.z)ᶜ = 0 := ae_iff.1 (ae_SS D)
  have h1 : (D.μW.prod D.μN) Set.univ ≤ (D.μW.prod D.μN) (SS D.z) + (D.μW.prod D.μN) (SS D.z)ᶜ := by
    rw [← Set.union_compl_self (SS D.z)]; exact measure_union_le _ _
  rw [hc0, add_zero] at h1
  exact lt_of_lt_of_le (lt_of_lt_of_le (pos_iff_ne_zero.2 hne) h1) (measure_mono hsub)
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
