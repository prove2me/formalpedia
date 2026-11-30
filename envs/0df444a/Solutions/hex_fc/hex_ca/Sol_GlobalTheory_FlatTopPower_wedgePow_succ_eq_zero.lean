-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.wedgePow_succ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:57.372805+00:00
-- url     : https://prove2.me/submissions/60bc88cb-e78d-413f-b833-d6e0ec551898

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
import Theorems.hex_36.hex_d3.Thm_GlobalTheory_FlatTopPower_wedgePow_eq_zero_of_not_linearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
namespace GlobalTheory.FlatTopPower
theorem _root_.solution {g : ℕ} (α : Fl g [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (g + 1) × Fin 2 → Fl g) : wedgePow α (g + 1) v = 0 := by
  refine wedgePow_eq_zero_of_not_linearIndependent α _ v fun hv => ?_
  have h := hv.fintype_card_le_finrank
  simp [Module.finrank_fintype_fun_eq_card] at h
  omega
end GlobalTheory.FlatTopPower
