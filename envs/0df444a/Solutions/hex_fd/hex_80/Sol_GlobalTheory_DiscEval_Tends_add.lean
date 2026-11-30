-- Prove2me | solution 1 for GlobalTheory.DiscEval.Tends.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:46.371263+00:00
-- url     : https://prove2.me/submissions/0e68a487-b595-49d7-a940-9eda1f1f8a77

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
namespace Tends
theorem _root_.solution {s t : ℕ → B} {y w : B} (h : Tends p i s y) (h' : Tends p i t w) :
    Tends p i (fun n => s n + t n) (y + w) := fun r => by
  obtain ⟨N, hN⟩ := h r
  obtain ⟨N', hN'⟩ := h' r
  refine ⟨max N N', fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := hN n (le_of_max_le_left hn)
  obtain ⟨z', hz'⟩ := hN' n (le_of_max_le_right hn)
  exact ⟨z + z', by rw [mul_add, map_add, ← hz, ← hz']; ring⟩
end Tends
end GlobalTheory.DiscEval
