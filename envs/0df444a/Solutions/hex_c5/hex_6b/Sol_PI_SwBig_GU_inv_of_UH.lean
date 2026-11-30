-- Prove2me | solution 1 for PI.SwBig.GU.inv_of_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:05.892554+00:00
-- url     : https://prove2.me/submissions/e3f65c70-e40b-4146-b3fd-08d4e84372c1

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_5a.hex_89.Thm_PI_SwBig_GU_Hpk_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution {g : Mat k r} (hg : g ∈ UH (Hpk k r)) :
    g⁻¹ = Hpk k r * gᴴ * Hpk k r ∧ g⁻¹ * g = 1 ∧ g * g⁻¹ = 1 := by
  have hU : gᴴ * Hpk k r * g = Hpk k r := hg
  have h1 : Hpk k r * gᴴ * Hpk k r * g = 1 := by
    calc Hpk k r * gᴴ * Hpk k r * g = Hpk k r * (gᴴ * Hpk k r * g) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Hpk_sq]
  have hinv := Matrix.inv_eq_left_inv h1
  refine ⟨hinv, ?_, ?_⟩
  · rw [hinv]; exact h1
  · rw [hinv]; exact mul_eq_one_comm.mp h1
end PI.SwBig.GU
