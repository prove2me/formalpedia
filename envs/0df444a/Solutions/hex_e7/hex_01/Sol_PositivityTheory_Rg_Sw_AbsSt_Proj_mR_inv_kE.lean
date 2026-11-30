-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.mR_inv_kE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:53:53.407558+00:00
-- url     : https://prove2.me/submissions/aa981559-402f-4bd8-b0a0-f6e514cbe287

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Theorems.hex_c4.hex_6b.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_kE
import Theorems.hex_d3.hex_39.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_inj
import Theorems.hex_39.hex_ee.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kE_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
theorem _root_.solution (hK : KIso) (a b : unitaryGroup (Fin n) ℂ) : mR (kE hK a b)⁻¹ = kM (a⁻¹ : unitaryGroup (Fin n) ℂ).1 (b⁻¹ : unitaryGroup (Fin n) ℂ).1 := by
  have h1 : kE hK a b * kE hK a⁻¹ b⁻¹ = 1 := by
    rw [kE_mul, mul_inv_cancel, mul_inv_cancel]
    apply mR_inj
    rw [mR_kE]
    exact (hK n).2.2.1
  have h2 : (kE hK a b)⁻¹ = kE hK a⁻¹ b⁻¹ := (eq_inv_of_mul_eq_one_right h1).symm
  rw [h2, mR_kE]
end PositivityTheory.Rg.Sw.AbsSt.Proj
