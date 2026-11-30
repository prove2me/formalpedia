-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.AvA.isOpen_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:32.200474+00:00
-- url     : https://prove2.me/submissions/7567e38e-a875-4d12-bc51-f43031118776

import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
import Theorems.hex_c6.hex_f6.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_mem_gmap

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
open Matrix
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace PositivityTheory.RgUd.Form.U.Lift2.AvA
theorem _root_.solution (g : GL (Fin n) k) (A : AddSubgroup (Fin n → k)) (hA : IsOpen (A : Set (Fin n → k))) :
    IsOpen (gmap g A : Set (Fin n → k)) := by
  have : (gmap g A : Set (Fin n → k)) =
      (fun x => (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) *ᵥ x) ⁻¹' (A : Set (Fin n → k)) := by
    ext x
    exact mem_gmap g A x
  rw [this]
  exact hA.preimage (continuous_const.matrix_mulVec continuous_id)
end PositivityTheory.RgUd.Form.U.Lift2.AvA
