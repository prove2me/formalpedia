-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Good.tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:33.278381+00:00
-- url     : https://prove2.me/submissions/eb6cddb7-8c39-4b0e-95b3-7c9d1242f6d9

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd
namespace Good
theorem _root_.solution {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R} (h : Good i l r I) {n : ℤ} (a : Cocycle A I n) :
    ∃ c b, Tri i l r a c b := by
  obtain ⟨c, hc⟩ := h.surj n a.1
  obtain ⟨b, hl, hr⟩ := h.glue (n + 1) (δ n (n + 1) c) 0 (by
    rw [pb, ← δ_ofHom_comp]
    change δ n (n + 1) (pb i c) = _
    rw [hc]; simp [pb])
  refine ⟨c, Cocycle.mk b (n + 1 + 1) rfl (h.ext _ _ _ ?_ ?_), hc, hl, hr⟩
  · rw [pb, ← δ_ofHom_comp]
    change δ _ _ (pb l b) = _
    rw [hl, δ_δ]; simp [pb]
  · rw [pb, ← δ_ofHom_comp]
    change δ _ _ (pb r b) = _
    rw [hr]; simp [pb]
end Good
end LateralTheory.CohomologicalPurity.Bd
