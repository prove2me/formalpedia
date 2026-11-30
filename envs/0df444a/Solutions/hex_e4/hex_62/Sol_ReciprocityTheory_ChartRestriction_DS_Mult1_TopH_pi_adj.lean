-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.pi_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:05.459018+00:00
-- url     : https://prove2.me/submissions/5615989f-fb96-416b-9cb9-029cc8628a9c

import Definitions.hex_db.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MinorsOnOfDD
import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul_inv
import Theorems.hex_02.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_gv
import Theorems.hex_ab.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_inv_mem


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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) {g : Mat k r} (hg : g ∈ UWset k r D.z) :
    ContinuousLinearMap.adjoint (D.π g) = D.π g⁻¹ := by
  have hgi := uw_inv_mem hg
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  let L : Wp →ₗᵢ[ℂ] Wp := { toLinearMap := (D.π g : Wp →ₗ[ℂ] Wp), norm_map' := D.π_unitary g hg }
  have h1 : D.π g (D.π g⁻¹ x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← D.π_rep.2 g hg g⁻¹ hgi, gv_mul_inv (uw_gv hg), D.π_rep.1]
    rfl
  calc ⟪D.π g⁻¹ x, y⟫_ℂ = ⟪L (D.π g⁻¹ x), L y⟫_ℂ := (L.inner_map_map _ _).symm
    _ = ⟪x, D.π g y⟫_ℂ := by
        show ⟪D.π g (D.π g⁻¹ x), D.π g y⟫_ℂ = _
        rw [h1]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
