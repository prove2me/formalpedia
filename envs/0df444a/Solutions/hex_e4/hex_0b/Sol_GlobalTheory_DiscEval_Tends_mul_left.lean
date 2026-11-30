-- Prove2me | solution 1 for GlobalTheory.DiscEval.Tends.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:50.167727+00:00
-- url     : https://prove2.me/submissions/02d0fff4-4407-4038-b609-779e1b6135fb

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
theorem _root_.solution (hp : IsUnit (p : B)) {c : B} (hc : ∃ (D : ℕ) (z : C), (p : B) ^ D * c = i z)
    {s : ℕ → B} {y : B} (h : Tends p i s y) : Tends p i (fun n => c * s n) (c * y) := fun r => by
  obtain ⟨D, w, hw⟩ := hc
  refine (h (D + r)).imp fun N hN n hn => ?_
  obtain ⟨z, hz⟩ := hN n hn
  refine ⟨w * z, ?_⟩
  simp only [← mul_sub, hz, map_mul, map_pow, map_natCast, ← hw]
  ring
end Tends
end GlobalTheory.DiscEval
