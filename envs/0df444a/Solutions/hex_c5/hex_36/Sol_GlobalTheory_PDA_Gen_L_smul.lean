-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.L_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:23.984359+00:00
-- url     : https://prove2.me/submissions/e8f44964-b91f-4162-99b2-2cca4ad8987e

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
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}
namespace GlobalTheory.PDA.Gen
theorem _root_.solution (a : B) (c : ι →₀ B) : L x (a • c) = a * L x c := by
  unfold L
  rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]
end GlobalTheory.PDA.Gen
