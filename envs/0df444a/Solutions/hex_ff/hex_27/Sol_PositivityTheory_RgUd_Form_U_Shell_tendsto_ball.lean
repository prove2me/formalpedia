-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.tendsto_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:23:08.735233+00:00
-- url     : https://prove2.me/submissions/e5640869-aaad-49ba-bef0-0cb544851027

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_6e.hex_dd.Thm_PositivityTheory_RgUd_Form_U_Shell_ball_pow_mono
import Theorems.hex_5d.hex_b3.Thm_PositivityTheory_RgUd_Form_U_Shell_exists_mem_ball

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
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution (m : ℕ) (z : kˣ) (hz : valuation k (z : k) < 1) (u₀ : kˣ) :
    Filter.Tendsto (fun t : ℕ => (⟨ball m (z⁻¹ ^ t * u₀), isLat_ball m _⟩ : {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  rintro ⟨A, hA⟩
  obtain ⟨T0, hT0⟩ := hA.1.elim_directed_cover
    (fun t : ℕ => (ball m (z⁻¹ ^ t * u₀) : Set (Fin (m + 1) → k)))
    (fun t => (isLat_ball m _).2)
    (fun x _ => Set.mem_iUnion.mpr (exists_mem_ball m z hz u₀ x))
    (Monotone.directed_le fun t t' htt' x hx => ball_pow_mono m z hz u₀ htt' hx)
  rw [Filter.eventually_atTop]
  exact ⟨T0, fun t ht x hx => ball_pow_mono m z hz u₀ ht (hT0 hx)⟩
end PositivityTheory.RgUd.Form.U.Shell
