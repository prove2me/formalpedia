-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.mir.isLat_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:55.356899+00:00
-- url     : https://prove2.me/submissions/8406e1aa-a707-490c-bdaf-38b8e1e63b15

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_ae.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexLatticeEqHaarDetStatement
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.mir
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.LeviSmoothness.mir
theorem _root_.solution {m : ℕ} {A B : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (hB : IsLat B) : IsLat (A ⊔ B) := by
  refine ⟨?_, AddSubgroup.isOpen_mono le_sup_left hA.2⟩
  have e : ((A ⊔ B : AddSubgroup (Fin (m + 1) → k)) : Set (Fin (m + 1) → k)) =
      (fun p : (Fin (m + 1) → k) × (Fin (m + 1) → k) => p.1 + p.2) '' ((A : Set _) ×ˢ (B : Set _)) := by
    ext x
    rw [SetLike.mem_coe, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact ⟨y, hy, z, hz, rfl⟩
  rw [e]
  exact (hA.1.prod hB.1).image continuous_add
end PositivityTheory.RgUd.Form.LeviSmoothness.mir
