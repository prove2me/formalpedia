-- Prove2me | solution 1 for UpperTheory.V.Cu.IrrKey.dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:45.259484+00:00
-- url     : https://prove2.me/submissions/d2f2b6ed-c72a-4409-9c77-fd7d01b75dea

import Mathlib
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey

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
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.IrrKey
variable {K : Type} [Field K]
namespace UpperTheory.V.Cu.IrrKey
theorem _root_.solution (h2 : (2 : K) ≠ 0) (v : Fin 4 → K) : Pm *ᵥ (Qp *ᵥ v) + Mm *ᵥ (Qm *ᵥ v) = v := by
  have h2' : (2 : K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  ext k
  fin_cases k <;> simp [Pm, Qp, Mm, Qm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · linear_combination (v 0) * h2'
  · linear_combination (v 1) * h2'
  · linear_combination (v 2) * h2'
  · linear_combination (v 3) * h2'
end UpperTheory.V.Cu.IrrKey
