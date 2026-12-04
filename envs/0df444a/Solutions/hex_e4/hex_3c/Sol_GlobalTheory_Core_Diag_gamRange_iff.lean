-- Prove2me | solution 1 for GlobalTheory.Core.Diag.gamRange_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:06.418267+00:00
-- url     : https://prove2.me/submissions/c653beb3-23a1-4982-bcd3-e44b2b5e7c95

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
namespace GlobalTheory.Core.Diag
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) :
    GamRange D large₂.sc.L ↔ 1 ≤ large₂.CGam ∧ 8 * large₂.CGam * ((D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) ≤ D.R.k := by
  have hL : 1 < large₂.sc.L := Real.one_lt_rpow large₂.sc.one_lt_alt large₂.sc.eps_pos
  have hp : (0 : ℝ) < (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := mul_pos (pow_five_mul_f_pos D) (by linarith)
  have hG : Real.log (AdmissibleBoundsFromSource.Gam D) = large₂.CGam * ((D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) := by
    unfold AdmissibleBoundsFromSource.Gam; rw [large₂.Gam_eq D.u₀]; ring
  unfold GamRange
  rw [hG, le_mul_iff_one_le_left hp, mul_assoc 8]
end GlobalTheory.Core.Diag
