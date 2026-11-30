-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.isExpType_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:47.497128+00:00
-- url     : https://prove2.me/submissions/7c45f158-d907-49eb-95aa-0b255c9e0535

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
namespace GlobalTheory.PDA.Gen
theorem _root_.solution : IsExpType (1 : PowerSeries B) := by
  intro m n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : m ≠ 0 := hm.ne'
    have h2 : m + n ≠ 0 := by omega
    simp [coeff_one, h1, h2]
end GlobalTheory.PDA.Gen
