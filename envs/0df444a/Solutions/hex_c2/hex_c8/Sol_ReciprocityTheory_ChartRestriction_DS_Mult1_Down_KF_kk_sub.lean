-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.kk_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:52.921223+00:00
-- url     : https://prove2.me/submissions/2f3226b2-2caf-4776-a85e-c7962cdcf6b7

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_e2.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
import Definitions.hex_45.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JKFinA
import Theorems.hex_d7.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_KF_kk_closed
import Theorems.hex_14.hex_5e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gv_one__86ba1f766043
import Theorems.hex_f5.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv
import Theorems.hex_10.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv_mul
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : IsClosedSubgroup (KK k r) where
  one_mem := ⟨SquareIntegrabilityOnOrbit.gv_one', one_mem _⟩
  mul_mem a ha b hb := ⟨gv_mul ha.1 hb.1, mul_mem ha.2 hb.2⟩
  inv_mem a ha := by
    refine ⟨gv_inv ha.1, ?_⟩
    have p1 : aᴴ * a = 1 := Matrix.mem_unitaryGroup_iff'.1 ha.2
    rw [Matrix.inv_eq_left_inv p1]
    refine Matrix.mem_unitaryGroup_iff.2 ?_
    show aᴴ * (aᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose, p1]
  unit a ha := Matrix.isUnit_det_of_left_inverse (gv_inv_mul ha.1)
  closed := kk_closed h
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
