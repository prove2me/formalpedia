-- Prove2me | solution 1 for GlobalTheory.SubringSeries.hasOrd_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:28.758354+00:00
-- url     : https://prove2.me/submissions/95047caa-8b7b-447a-98b8-3b87d9dd0a0d

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_3f.hex_48.Thm_GlobalTheory_SubringSeries_coeff_frob_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution (h2 : 2 ≤ p) {F : MvPowerSeries κ K} {N : ℕ} (hN : 1 ≤ N) (h : HasOrd N F) :
    HasOrd (N + 1) (frob p hp σ κ F) := by
  intro n hn
  rcases coeff_frob_cases (hp := hp) (σ := σ) F n with h0 | ⟨m, hm, h1⟩
  · exact h0
  · rw [h1, h m, map_zero]
    rw [← hm, map_nsmul, smul_eq_mul] at hn
    nlinarith
end GlobalTheory.SubringSeries
