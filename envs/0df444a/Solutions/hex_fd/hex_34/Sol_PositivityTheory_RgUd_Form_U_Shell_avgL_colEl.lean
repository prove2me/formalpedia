-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.avgL_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:03:01.230914+00:00
-- url     : https://prove2.me/submissions/197fde0d-7908-487c-8ee2-91d09f7368c8

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_e5.hex_bd.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_apply
import Theorems.hex_59.hex_c7.Thm_PositivityTheory_RgUd_Form_U_Shell_sum_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)} (hT : IsTr A H T) {v : V}
    (hv : FixH h π H v) {a : Fin (m + 1) → k} (ha : a ∈ A) : avgL h π T (π (colEl k m N h a) v) = avgL h π T v := by
  rw [avgL_apply, avgL_apply]
  congr 1
  rw [← sum_translate hT hv ha]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pi_colEl_add]
end PositivityTheory.RgUd.Form.U.Shell
