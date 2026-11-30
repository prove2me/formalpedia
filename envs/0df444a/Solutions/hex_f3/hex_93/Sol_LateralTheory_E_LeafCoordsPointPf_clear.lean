-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointPf.clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:54:14.771481+00:00
-- url     : https://prove2.me/submissions/60c6f211-8e74-41e1-b221-9cf7b84b00bb

import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPointPf
theorem _root_.solution {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B) (hP : P.IsPrime)
    (L N : Submodule B M) (hL : L.FG) (H : ∀ x ∈ L, ∃ s ∉ P, s • x ∈ N) :
    ∃ h ∉ P, ∀ x ∈ L, h • x ∈ N := by
  classical
  obtain ⟨S, rfl⟩ := hL
  have key : ∀ T : Finset M, T ⊆ S → ∃ h ∉ P, ∀ g ∈ T, h • g ∈ N := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨h, hh, hg⟩ := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
      obtain ⟨s, hs, hsa⟩ := H a (Submodule.subset_span (hT (Finset.mem_insert_self a T)))
      refine ⟨s * h, fun H' => (hP.mem_or_mem H').elim hs hh, ?_⟩
      intro g hg'
      rcases Finset.mem_insert.mp hg' with rfl | hg'
      · rw [mul_comm, mul_smul]; exact N.smul_mem h hsa
      · rw [mul_smul]; exact N.smul_mem s (hg g hg')
  obtain ⟨h, hh, hg⟩ := key S subset_rfl
  refine ⟨h, hh, fun x hx => ?_⟩
  have : Submodule.span B (S : Set M) ≤ N.comap (h • LinearMap.id) :=
    Submodule.span_le.mpr fun g hgS => by simpa using hg g hgS
  simpa using this hx
end LateralTheory.E.LeafCoordsPointPf
