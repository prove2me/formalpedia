-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torusS_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:09.814134+00:00
-- url     : https://prove2.me/submissions/9b8ed5a7-6419-485b-839e-2a524e0a3837

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Theorems.hex_5a.hex_db.Thm_CrystallineSemistableComparison_Pb_ra_tpow_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution [IsDomain R] (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) (hS : S.Nonempty) (k : Fin (n + 1)) :
    ∃ a' ∈ torusS K t S, a' ≠ 0 ∧ (t k : R) * a' ∈ torusS K t S := by
  classical
  by_cases h0 : (0 : Fin (n + 2)) ∈ S
  · exact ⟨1, one_mem _, one_ne_zero, by rw [mul_one]; exact t_mem_torusS t S h0 k⟩
  · obtain ⟨s, hs⟩ := hS
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), j.succ = s := Fin.exists_succ_eq.mpr fun h => h0 (h ▸ hs)
    refine ⟨tpow t (Pi.single j (-1)), tpow_mem_torusS t S _ ⟨fun i hi => ?_, fun _ => ?_⟩,
      by unfold tpow; exact Units.ne_zero _, ?_⟩
    · rw [Pi.single_apply]
      split_ifs with h
      · subst h; exact absurd hs hi
      · exact le_rfl
    · simp
    · have : (t k : R) * tpow t (Pi.single j (-1)) = tpow t (Pi.single k 1 + Pi.single j (-1)) := by
        rw [ra_tpow_add, ra_tpow_single t k 1, zpow_one]
      rw [this]
      refine tpow_mem_torusS t S _ ⟨fun i hi => ?_, fun _ => ?_⟩
      · have hij : i ≠ j := fun h => hi (h ▸ hs)
        simp only [Pi.add_apply, Pi.single_apply, hij, if_false, add_zero]
        split_ifs <;> norm_num
      · simp [Finset.sum_add_distrib]
end CrystallineSemistableComparison.Pb
