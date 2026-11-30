-- Prove2me | solution 1 for BaseChangeColon.evL_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:11:39.174929+00:00
-- url     : https://prove2.me/submissions/68b7be9b-f109-43b2-9051-d7d45b69b99f

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution (φ : (σ →₀ ℕ) → ℝ) (c : ℝ) (H : MvPolynomial σ ℝ) :
    evL φ (C c * H) = c * evL φ H := by
  rw [C_mul', map_smul, smul_eq_mul]
end BaseChangeColon
