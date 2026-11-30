-- Prove2me | solution 1 for UpperTheory.Aff.ratio1_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:20.812082+00:00
-- url     : https://prove2.me/submissions/8ecfa7ed-2089-4efe-b2e6-734c63c5e047

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)
namespace UpperTheory.Aff
theorem _root_.solution (d : ℕ) : (ratio1 D d).Const := by
  intro A _ x y h
  obtain ⟨h1, u, h2⟩ := h
  have hy : IsUnit (y.1.1.2 (Fin.last d)) := y.2
  have hx : x.1.1.2 (Fin.last d) = (u : A) * y.1.1.2 (Fin.last d) := congrFun h2 _
  obtain ⟨w, hw⟩ := hy
  refine Prod.ext h1 (funext fun j => ?_)
  change x.1.1.2 j.castSucc * Ring.inverse (x.1.1.2 (Fin.last d)) =
    y.1.1.2 j.castSucc * Ring.inverse (y.1.1.2 (Fin.last d))
  rw [hx, congrFun h2 j.castSucc, ← hw, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv, Units.val_mul,
    mul_comm ((u⁻¹ : Aˣ) : A)]
  simp only [Units.val_mul, mul_assoc]
  linear_combination ((y.1.1.2 j.castSucc) * ((w⁻¹ : Aˣ) : A)) * Units.mul_inv u
end UpperTheory.Aff
