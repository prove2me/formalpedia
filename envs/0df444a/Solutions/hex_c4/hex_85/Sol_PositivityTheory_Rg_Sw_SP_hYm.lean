-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.hYm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:10.653241+00:00
-- url     : https://prove2.me/submissions/6c53d9fc-54e9-4303-94be-7854404cecd1

import Mathlib
import Definitions.hex_72.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeSt
import Definitions.hex_de.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeH
import Theorems.hex_29.hex_3f.Thm_PositivityTheory_Rg_Sw_SP_inv_line
import Theorems.hex_e8.hex_b9.Thm_PositivityTheory_Rg_Sw_SP_mX
import Theorems.hex_fc.hex_d9.Thm_PositivityTheory_Rg_Sw_SP_diff_inv_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution : HYm := by
  intro n s x v h a d
  have e : (fun t : ℂ => Ym s (x + t • v) a d) =
      fun t : ℂ => ((1 - (Complex.I * s) • Matrix.of x) + t • (-(Complex.I * s) • Matrix.of v))⁻¹ a d := by
    funext t
    simp only [Ym]
    rw [mX s x v t]
  rw [e]
  have := inv_line _ _ h (diff_inv_X s x v h) a d
  convert this using 1
  simp only [Ym, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
  ring
end PositivityTheory.Rg.Sw.SP
