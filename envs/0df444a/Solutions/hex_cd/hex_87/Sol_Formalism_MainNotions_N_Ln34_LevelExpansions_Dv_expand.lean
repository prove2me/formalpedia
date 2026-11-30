-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Dv.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:20.491843+00:00
-- url     : https://prove2.me/submissions/cc86bd4c-24fa-45f8-b00d-58d146e83c49

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
namespace Dv
theorem _root_.solution {y : Z → PowerSeries LL} (H : Dv ev O y) (N : ℕ) : ∀ a : A, ∃ (p : ℕ → O) (a' : A),
    ∀ z, ev z a = ∑ k ∈ range N, C (algebraMap O LL (p k)) * y z ^ k + y z ^ N * ev z a' := by
  induction N with
  | zero => intro a; exact ⟨fun _ => 0, a, fun z => by simp⟩
  | succ N ih =>
    intro a
    obtain ⟨o, a₁, ha⟩ := H a
    obtain ⟨p, a', hp⟩ := ih a₁
    refine ⟨fun k => if k = 0 then o else p (k - 1), a', fun z => ?_⟩
    have key : ∑ k ∈ range (N + 1), C (algebraMap O LL (if k = 0 then o else p (k - 1))) * y z ^ k
        = C (algebraMap O LL o) + y z * ∑ k ∈ range N, C (algebraMap O LL (p k)) * y z ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · first
        | rw [if_pos rfl, pow_zero, mul_one]
        | simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_neg (show k + 1 ≠ 0 by omega), Nat.add_sub_cancel]
        ring
    rw [key, ha z, hp z]
    ring
end Dv
end Formalism.MainNotions.N.Ln34.LevelExpansions
