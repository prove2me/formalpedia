-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.avgL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:22.008168+00:00
-- url     : https://prove2.me/submissions/d6558e74-9c49-4b54-b518-7e06b986c6dd

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_e5.hex_bd.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_apply
import Theorems.hex_e5.hex_82.Thm_PositivityTheory_RgUd_Form_U_Shell_IsTr_card_ne
import Theorems.hex_fd.hex_34.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_colEl
import Theorems.hex_27.hex_88.Thm_PositivityTheory_RgUd_Form_U_Shell_colEl_avgL
import Theorems.hex_91.hex_e3.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_of_inv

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
theorem _root_.solution {A H H' : AddSubgroup (Fin (m + 1) → k)} {T T' : Finset (Fin (m + 1) → k)} {v : V} (hT : IsTr A H T)
    (hv : FixH h π H v) (hT' : IsTr A H' T') (hv' : FixH h π H' v) : avgL h π T v = avgL h π T' v := by
  have h1 : avgL h π T (avgL h π T' v) = avgL h π T' v :=
    avgL_of_inv hT fun a ha => colEl_avgL hT' hv' ha
  rw [← h1, avgL_apply h π T' v, map_smul, map_sum,
    Finset.sum_congr rfl fun t ht => avgL_colEl hT hv (hT'.2.2.1 t ht), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hT'.card_ne, one_smul]
end PositivityTheory.RgUd.Form.U.Shell
