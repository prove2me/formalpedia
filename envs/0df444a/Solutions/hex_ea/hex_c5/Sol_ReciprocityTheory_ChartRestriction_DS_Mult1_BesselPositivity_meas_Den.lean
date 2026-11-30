-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.meas_Den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:50:47.047308+00:00
-- url     : https://prove2.me/submissions/10fb47cf-4c75-445d-b01b-c76efe086fba

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_cont_gN
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf
import Theorems.hex_b7.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cont_sP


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
theorem _root_.solution : Measurable (fun y : Mt k r => Den D (Matrix.of y)) := by
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have h : StronglyMeasurable (fun w : Mt k r × (Mt k r × Mt k r) => rho (Matrix.of w.1 * sP w.2)) :=
    ((bp_cont_gN.comp ((continuous_fst (X := Mt k r) (Y := Mt k r × Mt k r)).matrix_mul
      (cont_sP.comp continuous_snd))).measurable.pow_const _).stronglyMeasurable
  exact (h.integral_prod_right' (ν := D.μW.prod D.μN)).measurable
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
