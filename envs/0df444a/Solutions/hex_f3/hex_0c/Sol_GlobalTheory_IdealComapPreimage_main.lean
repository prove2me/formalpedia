-- Prove2me | solution 1 for GlobalTheory.IdealComapPreimage.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:11:42.129892+00:00
-- url     : https://prove2.me/submissions/f22151f2-2346-406e-895c-9cbe4471c8b8

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqComap
import Theorems.hex_70.hex_09.Thm_GlobalTheory_IdealComapPreimage_ideal_eq_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IdealComapPreimage
open IsDedekindDomain
namespace GlobalTheory.IdealComapPreimage
theorem _root_.solution : ∀ {p : ℕ}, Nat.Prime p → ∀ {v v' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)}, (↑p : NumberField.RingOfIntegers ℚ) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal v → (↑p : NumberField.RingOfIntegers ℚ) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal v' → v = v' := by
  intro p hp v v' hv hv'
  apply HeightOneSpectrum.ext
  rw [ideal_eq_comap hp v hv, ideal_eq_comap hp v' hv']
end GlobalTheory.IdealComapPreimage
