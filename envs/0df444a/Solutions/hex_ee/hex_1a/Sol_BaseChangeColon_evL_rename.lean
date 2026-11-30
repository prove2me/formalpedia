-- Prove2me | solution 1 for BaseChangeColon.evL_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:32.112171+00:00
-- url     : https://prove2.me/submissions/c5e3cdae-a30a-4d81-8182-d8c8ff27b400

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Theorems.hex_55.hex_f2.Thm_BaseChangeColon_evL_monomial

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
theorem _root_.solution (e : σ → σ') (φ : (σ' →₀ ℕ) → ℝ) (H : MvPolynomial σ ℝ) :
    evL φ (rename e H) = evL (fun μ => φ (μ.mapDomain e)) H := by
  refine MvPolynomial.induction_on' H (fun μ c => ?_) (fun p q hp hq => ?_)
  · rw [rename_monomial, evL_monomial, evL_monomial]
  · rw [map_add, map_add, map_add, hp, hq]
end BaseChangeColon
