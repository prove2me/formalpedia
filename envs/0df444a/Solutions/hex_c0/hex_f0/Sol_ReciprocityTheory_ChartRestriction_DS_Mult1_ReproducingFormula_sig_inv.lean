-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.sig_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:51:33.700303+00:00
-- url     : https://prove2.me/submissions/65fc311e-649f-4c7c-8b8b-15438e549466

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_df.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_GV_mul_inv
import Theorems.hex_79.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_inv_mem_G
import Theorems.hex_aa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_rep_inv_eq_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (X : SigData k r) (hCG : IsClosedSubgroup (GV k r)) {x : Mat k r} (hx : x ∈ GV k r) :
    X.σ x⁻¹ = ContinuousLinearMap.adjoint (X.σ x) :=
  rep_inv_eq_adjoint X.rep.1 X.rep.2.1 hx (inv_mem_G hCG hx) (GV_mul_inv hx)
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
