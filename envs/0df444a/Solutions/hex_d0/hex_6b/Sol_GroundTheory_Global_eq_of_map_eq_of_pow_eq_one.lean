-- Prove2me | solution 1 for GroundTheory.Global.eq_of_map_eq_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:16.974369+00:00
-- url     : https://prove2.me/submissions/4caa814b-aedf-4729-a1eb-37d39cf58dfd

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Theorems.hex_a7.hex_9d.Thm_GroundTheory_Global_isPrimitiveRoot_map_of_natCast_ne_zero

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
theorem _root_.solution {ζ : R} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (hn : (n : S) ≠ 0) {η η' : R} (hη : η ^ n = 1) (hη' : η' ^ n = 1) (h : f η = f η') :
    η = η' := by
  have hf := isPrimitiveRoot_map_of_natCast_ne_zero f hζ hn
  obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη'
  rw [map_pow, map_pow] at h
  rw [hf.pow_inj hj hk h]
end GroundTheory.Global
