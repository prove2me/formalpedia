-- Prove2me | solution 1 for LateralTheory.E.TowerFinPf.relY_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:46.287206+00:00
-- url     : https://prove2.me/submissions/801bc38a-26e2-4995-8124-85b4243d4055

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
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
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
namespace LateralTheory.E.TowerFinPf
theorem _root_.solution {A B A' B' : HomotopyCategory (Shv R) (ComplexShape.up ℤ)} (g : A ⟶ B) (g' : A' ⟶ B')
    (e₁ : A' ≅ A) (e₂ : B' ≅ B) (w : g' ≫ e₂.hom = e₁.hom ≫ g) (h : Tri.RelY (Yres R F) n g) :
    Tri.RelY (Yres R F) n g' := by
  have w' : g ≫ e₂.inv = e₁.inv ≫ g' := by
    rw [Iso.eq_inv_comp, ← assoc, ← w, assoc, Iso.hom_inv_id, comp_id]
  refine ⟨fun y => ?_, fun x₁ x₂ hx => ?_⟩
  · obtain ⟨x, hx⟩ := h.1 (e₁.inv ≫ y)
    refine ⟨e₂.hom ≫ x, ?_⟩
    simp only at hx ⊢
    rw [← assoc, w, assoc, hx, Iso.hom_inv_id_assoc]
  · simp only at hx
    have : e₂.inv ≫ x₁ = e₂.inv ≫ x₂ := h.2 (by
      simp only
      rw [← assoc, w', assoc, hx, ← assoc, ← w', assoc])
    simpa using congrArg (e₂.hom ≫ ·) this
end LateralTheory.E.TowerFinPf
