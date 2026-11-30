-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.sub_colEl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:40.156311+00:00
-- url     : https://prove2.me/submissions/8a78c523-9a92-423a-903c-9bc1273493da

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Theorems.hex_e6.hex_4a.Thm_PositivityTheory_RgUd_Form_U_Shell_derChar_colEl
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (x : Fin (m + 1) → k) (v : V) :
    v - π (colEl k m N h x) v ∈ DerKer k ψ π m := by
  have hm : π (colEl k m N h x) v - ((derChar k ψ N (m + 1) ⟨colEl k m N h x, colEl_mem_derUnip h x⟩ : ℂˣ) : ℂ) • v ∈
      DerKer k ψ π m := Submodule.subset_span ⟨⟨_, colEl_mem_derUnip h x⟩, v, rfl⟩
  rw [derChar_colEl, Units.val_one, one_smul] at hm
  rw [← neg_sub]
  exact neg_mem hm
end PositivityTheory.RgUd.Form.U.Shell
