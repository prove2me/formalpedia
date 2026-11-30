-- Prove2me | solution 1 for GlobalTheory.Shin.HcGal.toG_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:23.055347+00:00
-- url     : https://prove2.me/submissions/2f433161-6823-4052-aba3-a94724826df0

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_Shin_HcGal_gal_coe
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_Shin_HcGal_isUnit_map_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcGal
variable {F F' : Type} [Field F] [Field F']
namespace GlobalTheory.Shin.HcGal
theorem _root_.solution (t : F →+* F') {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    toG (M.map t) = gal t n (toG M) := by
  unfold toG
  by_cases h : IsUnit M
  · rw [dif_pos h, dif_pos ((isUnit_map_iff t M).2 h)]
    apply Units.ext
    rw [gal_coe, IsUnit.unit_spec, IsUnit.unit_spec]
  · rw [dif_neg h, dif_neg (fun h' => h ((isUnit_map_iff t M).1 h')), map_one]
end GlobalTheory.Shin.HcGal
