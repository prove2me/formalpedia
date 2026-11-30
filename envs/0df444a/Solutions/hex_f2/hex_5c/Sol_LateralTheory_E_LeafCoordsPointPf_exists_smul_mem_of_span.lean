-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointPf.exists_smul_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:44.694136+00:00
-- url     : https://prove2.me/submissions/f18c3884-6518-4885-b727-d6b5c21462de

import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfDefectZero
import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Theorems.hex_dc.hex_9d.Thm_GlobalTheory_SS_DefectZero_exists_smul_eq_zero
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
open scoped Pointwise TensorProduct
namespace LateralTheory.E.LeafCoordsPointPf
theorem _root_.solution {B M ι : Type} [CommRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (P : Ideal B) [P.IsPrime] (g : ι → M)
    (hg : Submodule.span P.ResidueField (Set.range fun i => (1 : P.ResidueField) ⊗ₜ[B] g i) = ⊤) (m : M) :
    ∃ s ∉ P, s • m ∈ Submodule.span B (Set.range g) := by
  set N := Submodule.span B (Set.range g)
  let f := LinearMap.baseChange P.ResidueField N.mkQ
  have hf : Function.Surjective f := LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective N)
  have hr : LinearMap.range f = ⊥ := by
    rw [LinearMap.range_eq_map, ← hg, Submodule.map_span, Submodule.span_eq_bot]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have : g i ∈ N := Submodule.subset_span (Set.mem_range_self i)
    simp [f, (Submodule.Quotient.mk_eq_zero N).mpr this]
  have : Subsingleton (P.ResidueField ⊗[B] (M ⧸ N)) := by
    have h0 : ∀ z : P.ResidueField ⊗[B] (M ⧸ N), z = 0 := fun z => by
      obtain ⟨w, rfl⟩ := hf z
      have : f w ∈ LinearMap.range f := ⟨w, rfl⟩
      rw [hr] at this
      exact this
    exact ⟨fun a b => by rw [h0 a, h0 b]⟩
  obtain ⟨u, hu, hum⟩ := GlobalTheory.SS.DefectZero.exists_smul_eq_zero B P.ResidueField (M ⧸ N) (N.mkQ m)
  refine ⟨u, fun H => hu (Ideal.algebraMap_residueField_eq_zero.mpr H), ?_⟩
  have : (Submodule.Quotient.mk (u • m) : M ⧸ N) = 0 := by rw [Submodule.Quotient.mk_smul]; exact hum
  exact (Submodule.Quotient.mk_eq_zero N).mp this
end LateralTheory.E.LeafCoordsPointPf
