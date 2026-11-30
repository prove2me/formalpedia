-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.inj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:35.211933+00:00
-- url     : https://prove2.me/submissions/5f211aca-cb6d-47e1-be9b-8223b1a56bae

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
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
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
omit [HomologicalComplex.HasHomotopyCofiber φ]
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution (n m : ℤ) (hm : m + 1 = n) :
    Function.Injective (cpre (Cocycle.ofHom φ) M n n (zero_add n)) ↔
      ∀ b : Cochain B M n, δ n (n + 1) b = 0 → ∀ g : Cochain A M m,
        δ m n g = (Cochain.ofHom φ).comp b (zero_add n) → ∃ y : Cochain B M m, δ m n y = b := by
  constructor
  · intro hi b hb g hg
    have h0 : cpre (Cocycle.ofHom φ) M n n (zero_add n) (CohomologyClass.mk (Cocycle.mk b (n + 1) rfl hb)) = 0 := by
      rw [cpre_mk, CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m hm]
      exact ⟨g, by simp [zcomp, hg]⟩
    have h1 := (injective_iff_map_eq_zero _).1 hi _ h0
    rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m hm] at h1
    simpa using h1
  · intro h
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := x.mk_surjective
    rw [cpre_mk, CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m hm] at hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨y, hy⟩ := h b.1 (Cocycle.δ_eq_zero _ _) g (by simpa [zcomp] using hg)
    rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m hm]
    exact ⟨y, hy⟩
end LateralTheory.E.LeafRelPf
