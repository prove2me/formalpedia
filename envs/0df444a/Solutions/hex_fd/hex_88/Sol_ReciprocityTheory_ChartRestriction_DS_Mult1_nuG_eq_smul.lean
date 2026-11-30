-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.nuG_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:35.544919+00:00
-- url     : https://prove2.me/submissions/d9b3dcb6-beaa-474c-980b-11c92c6441e4

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_91.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_map_nuG
import Theorems.hex_ef.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_left
import Theorems.hex_95.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ nuG μ = c • Formalism.REAL.muG (epsG k r) := by
  haveI := nuG_left hμ
  haveI := nuG_finite hμ
  haveI hHaar : (Formalism.REAL.muG (epsG k r)).IsHaarMeasure := by
    first
      | infer_instance
      | (unfold Formalism.REAL.muG; infer_instance)
  have hE := Measure.isMulLeftInvariant_eq_smul (nuG μ) (Formalism.REAL.muG (epsG k r))
  refine ⟨Measure.haarScalarFactor (nuG μ) (Formalism.REAL.muG (epsG k r)), ?_, hE⟩
  intro h0
  rw [h0, zero_smul] at hE
  apply hμ.ne_zero
  rw [← map_nuG hμ, hE, Measure.map_zero]
end ReciprocityTheory.ChartRestriction.DS.Mult1
