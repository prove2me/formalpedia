-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.IsTr.card_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:20.0943+00:00
-- url     : https://prove2.me/submissions/46c26bbe-9e7e-490e-8cc5-ed255b385b5d

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall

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
namespace IsTr
theorem _root_.solution {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)} (hT : IsTr A H T) :
    (T.card : ℂ) ≠ 0 := by
  obtain ⟨t, ⟨ht, -⟩, -⟩ := hT.2.2.2 0 A.zero_mem
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem ht)
end IsTr
end PositivityTheory.RgUd.Form.U.Shell
