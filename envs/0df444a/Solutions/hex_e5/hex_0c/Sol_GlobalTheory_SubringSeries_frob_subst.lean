-- Prove2me | solution 1 for GlobalTheory.SubringSeries.frob_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:23:52.409857+00:00
-- url     : https://prove2.me/submissions/92a4e5a4-bda3-47bf-84f4-808b22d5b64b

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_SubringSeries_frob_apply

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
theorem _root_.solution {ι : Type} [Finite ι] {a : ι → MvPowerSeries κ K} (ha : ∀ i, constantCoeff (a i) = 0)
    (E : MvPowerSeries ι K) :
    frob p hp σ κ (subst a E) = subst (fun i => frob p hp σ κ (a i)) (map σ E) := by
  rw [frob_apply, map_subst (hasSubst_of_constantCoeff_zero ha), expand_subst]
  · rfl
  · exact hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, ha, map_zero]
end GlobalTheory.SubringSeries
