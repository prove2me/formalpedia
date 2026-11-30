-- Prove2me | solution 1 for GlobalTheory.DiscEval.Tends.const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:03:20.218937+00:00
-- url     : https://prove2.me/submissions/aa27332a-c8c1-4e05-942a-f3e9b4a4fced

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
theorem _root_.solution (y : B) : Tends p i (fun _ => y) y := fun _ => ⟨0, fun _ _ => ⟨0, by simp⟩⟩
end Tends
end GlobalTheory.DiscEval
