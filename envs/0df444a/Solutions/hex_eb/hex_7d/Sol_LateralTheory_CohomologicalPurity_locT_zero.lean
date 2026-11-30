-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.locT_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:12.567258+00:00
-- url     : https://prove2.me/submissions/90bacd20-b3d9-48d1-be90-517eaef946f5

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_9d.hex_b2.Thm_P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923
import Theorems.hex_78.hex_d0.Thm_LateralTheory_CohomologicalPurity_locT_app
import Theorems.hex_18.hex_20.Thm_LateralTheory_CohomologicalPurity_locD_map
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution [IsFiltered J] (hc : IsColimit (Cocone.mk _ t)) (j : J)
    (c : Localization.Away ((s.app j).hom f)) (hc0 : (locT f D s φ t he).app j c = 0) :
    ∃ (k : J) (g : j ⟶ k), (locD f D s).map g c = 0 := by
  have hc' := isColimitOfPreserves (forget CommRingCat) hc
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((s.app j).hom f)) c
  rw [locT_app, awMap_mk'] at hc0
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := (IsLocalization.mk'_eq_zero_iff (R := B) (M := Submonoid.powers (φ f)) (S := Localization.Away (φ f)) _ _).1 hc0
  have h1 : (t.app j).hom ((s.app j).hom f ^ p * x) = (t.app j).hom 0 := by
    rw [map_mul, map_pow, t_eq D s φ t he, map_zero]; exact hp
  obtain ⟨k, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc' _ _).1 h1
  refine ⟨k, g, ?_⟩
  rw [locD_map, awMap_mk']
  refine (IsLocalization.mk'_eq_zero_iff (S := Localization.Away ((s.app k).hom f)) _ _).2 ⟨⟨_, pow_mem (Submonoid.mem_powers _) p⟩, ?_⟩
  change (D.map g).hom ((s.app j).hom f ^ p * x) = (D.map g).hom 0 at hg
  rw [map_mul, map_pow, ocb_s_nat f D s g] at hg
  simpa using hg
end LateralTheory.CohomologicalPurity
