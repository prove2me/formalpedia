-- Prove2me | solution 1 for GroundTheory.Global.existsUnique_pow_eq_one_of_isPrimitiveRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:54.47084+00:00
-- url     : https://prove2.me/submissions/14e294ec-2a2f-4c75-9717-b41cb3cd7cc7

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Theorems.hex_a7.hex_9d.Thm_GroundTheory_Global_isPrimitiveRoot_map_of_natCast_ne_zero
import Theorems.hex_d0.hex_6b.Thm_GroundTheory_Global_eq_of_map_eq_of_pow_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open Polynomial NumberField IsDedekindDomain IsLocalRing
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
namespace GroundTheory.Global
theorem _root_.solution {ζ : R} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : S) ≠ 0) {w : S} (hw : w ^ n = 1) :
    ∃! η : R, η ^ n = 1 ∧ f η = w := by
  have hf := isPrimitiveRoot_map_of_natCast_ne_zero f hζ hn
  obtain ⟨i, -, e⟩ := hf.eq_pow_of_pow_eq_one hw
  have hi : (ζ ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨ζ ^ i, ⟨hi, by rw [map_pow, e]⟩, ?_⟩
  rintro η ⟨hη, hfη⟩
  exact eq_of_map_eq_of_pow_eq_one f hζ hn hη hi (by rw [hfη, map_pow, e])
end GroundTheory.Global
