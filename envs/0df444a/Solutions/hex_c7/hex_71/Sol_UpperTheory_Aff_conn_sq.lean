-- Prove2me | solution 1 for UpperTheory.Aff.conn_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:15.511133+00:00
-- url     : https://prove2.me/submissions/20a8855e-f766-404a-a3d1-ad36ea03fc04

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
open LateralTheory.E.t_E6Cut
variable {R : Type} [CommRing R] (F : Shv R)
namespace UpperTheory.Aff
theorem _root_.solution (c : ℤ) {A B A' B' : Spc} (f : A ⟶ B) (f' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B') (h : f ≫ v = u ≫ f')
    (hu : Eqv R u F) (hv : Eqv R v F) : Conn R F c f ↔ Conn R F c f' := by
  have key : ∀ n, (pull R f F n ∘ pull R v F n) = pull R u F n ∘ pull R f' F n := fun n => by
    funext x
    simp only [Function.comp]
    rw [← pull_comp, ← pull_comp, h]
  have hb : ∀ n, Function.Bijective (pull R f F n) ↔ Function.Bijective (pull R f' F n) := fun n => by
    rw [← Function.Bijective.of_comp_iff (pull R f F n) (hv n), key n, Function.Bijective.of_comp_iff' (hu n)]
  have hi : ∀ n, Function.Injective (pull R f F n) ↔ Function.Injective (pull R f' F n) := fun n => by
    rw [← Function.Injective.of_comp_iff' (pull R f F n) (hv n), key n, Function.Injective.of_comp_iff (hu n).1]
  constructor
  · intro hc n
    exact ⟨fun h' => (hb n).1 ((hc n).1 h'), fun h' => (hi n).1 ((hc n).2 h')⟩
  · intro hc n
    exact ⟨fun h' => (hb n).2 ((hc n).1 h'), fun h' => (hi n).2 ((hc n).2 h')⟩
end UpperTheory.Aff
