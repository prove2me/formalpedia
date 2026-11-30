-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.Iv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:45.519408+00:00
-- url     : https://prove2.me/submissions/ef5aa0ae-5204-415a-a008-448bb1de361d

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Theorems.hex_0f.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_det_unit_G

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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hCW : ClosedW) (hCN : ClosedN) (hUN : UWNormal)
    {p : Mt k r × Mt k r} (hp : p ∈ SS z) : Iv p ∈ SS z := by
  have hi : (Matrix.of p.1 : Mat k r)⁻¹ ∈ UWset k r z := (hCW k r z).inv_mem _ hp.1
  refine ⟨hi, ?_⟩
  have h2 := (hUN k r z hz _ hi _ ((hCN k r).inv_mem _ hp.2)).1
  have e : ((Matrix.of p.1 : Mat k r)⁻¹)⁻¹ = Matrix.of p.1 := Matrix.nonsing_inv_nonsing_inv _ (det_unit_G hp.1.1)
  show (Matrix.of p.1 : Mat k r)⁻¹ * (Matrix.of p.2 : Mat k r)⁻¹ * ((Matrix.of p.1 : Mat k r)⁻¹)⁻¹ ∈ Nset k r
  exact h2
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
