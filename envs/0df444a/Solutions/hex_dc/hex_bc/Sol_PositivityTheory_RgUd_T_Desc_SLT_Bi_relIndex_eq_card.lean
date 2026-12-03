-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:34:55.136595+00:00
-- url     : https://prove2.me/submissions/9204b0e8-2cb6-4041-9faf-b75b0f6123c9

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (H : AddSubgroup (Matrix (Fin n) (Fin n) k))
    (f : LatO Z →ₗ[𝒪[k]] LatO Z) (hH : ∀ x, x ∈ H ↔ ∃ y, (f y : Matrix (Fin n) (Fin n) k) = x) :
    H.relIndex (Lat Z 0) = Nat.card (LatO Z ⧸ LinearMap.range f) := by
  let φ : LatO Z →+ Lat Z 0 :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun x => ⟨⟨x.1, x.2⟩, rfl⟩
  have e : (H.addSubgroupOf (Lat Z 0)).comap φ = (LinearMap.range f).toAddSubgroup := by
    ext x
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, hH, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ hφ, e]
  rfl
end PositivityTheory.RgUd.T.Desc.SLT.Bi
