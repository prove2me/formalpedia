-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.LD.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:36.960386+00:00
-- url     : https://prove2.me/submissions/e5700106-260b-4600-a15e-f6cfb9ac9121

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.DlogOne
namespace GlobalTheory.Sieg.DlogOne
namespace LD
theorem _root_.solution {f : ℂ → ℂ} {L z : ℂ} (hf : LD f L z) (k : ℕ) : LD (fun w => f w ^ k) (k * L) z := by
  induction k with
  | zero => simpa [LD] using hasDerivAt_const z (1 : ℂ)
  | succ k ih =>
    have := ih.mul hf
    simp only [← pow_succ] at this
    convert this using 1; push_cast; ring
end LD
end GlobalTheory.Sieg.DlogOne
