-- Prove2me | solution 1 for GlobalTheory.ThBe0.Inhab.coeff_zero_logF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:42:07.386678+00:00
-- url     : https://prove2.me/submissions/da94b25d-94bd-414a-9b10-3d0f6b9d8236

import Mathlib
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstPairPadicComplexOfConstantCoeffZero
import Theorems.hex_b4.hex_51.Thm_GlobalTheory_ThBe0_Inhab_coeff_logF_cases
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThBe0 GlobalTheory.ThBe0.Inhab
open MvPowerSeries Formalism.FG.InjVAux GlobalTheory.SubringSeries Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThBe0
variable {l : ℕ} [hl : Fact l.Prime] {κ : Type}
namespace GlobalTheory.ThBe0.Inhab
theorem _root_.solution : PowerSeries.coeff 0 (logF l) = 0 := by
  rcases coeff_logF_cases (l := l) 0 with h | ⟨j, h⟩
  · exact h.1
  · exact absurd h.symm (pow_ne_zero _ hl.out.ne_zero)
end GlobalTheory.ThBe0.Inhab
