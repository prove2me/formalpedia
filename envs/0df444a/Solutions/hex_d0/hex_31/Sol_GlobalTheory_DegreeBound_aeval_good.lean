-- Prove2me | solution 1 for GlobalTheory.DegreeBound.aeval_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T14:30:14.39082+00:00
-- url     : https://prove2.me/submissions/91d977c3-94eb-4124-a073-bbada9e461d2

import Mathlib
import Definitions.hex_88.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfIntegralAtInfinity
import Theorems.hex_61.hex_95.Thm_GlobalTheory_DegreeBound_good_mono
import Theorems.hex_3a.hex_57.Thm_GlobalTheory_DegreeBound_good_add
import Theorems.hex_6e.hex_b3.Thm_GlobalTheory_DegreeBound_good_mul
import Theorems.hex_9e.hex_c8.Thm_GlobalTheory_DegreeBound_good_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.DegreeBound
variable {K : Type} [Field K] {D : ℕ}
namespace GlobalTheory.DegreeBound
theorem _root_.solution {ι : Type} {y : Fin D → K} {j : Fin D} {z : ι → K}
    (hz : ∀ i, ∃ N, Good y j N (z i)) (a : MvPolynomial ι ℤ) : ∃ N, Good y j N (aeval z a) := by
  refine MvPolynomial.induction_on (motive := fun a => ∃ N, Good y j N (aeval z a)) a ?_ ?_ ?_
  · intro r; exact ⟨0, by rw [aeval_C]; exact good_algebraMap y j r⟩
  · rintro p p' ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨N + N', ?_⟩
    rw [map_add]
    exact good_add (good_mono hN N') (by rw [add_comm]; exact good_mono hN' N)
  · rintro p i ⟨N, hN⟩
    obtain ⟨M, hM⟩ := hz i
    exact ⟨N + M, by rw [map_mul, aeval_X]; exact good_mul hN hM⟩
end GlobalTheory.DegreeBound
