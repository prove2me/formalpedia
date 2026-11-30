-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.GV_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:40:04.117717+00:00
-- url     : https://prove2.me/submissions/bfce7ef5-b561-4728-a96c-f29b084b8251

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_10.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_UH_left_inv
import Theorems.hex_a7.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_GV_inv_eq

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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution {k r : ℕ} {g : Mat k r} (hg : g ∈ GV k r) : g * g⁻¹ = 1 := by
  rw [GV_inv_eq hg]; exact mul_eq_one_comm.mp (UH_left_inv k r hg)
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
