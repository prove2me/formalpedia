-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.ee_int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:21.504896+00:00
-- url     : https://prove2.me/submissions/6bf8a999-1270-42f7-8295-bdc8f27f07f6

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP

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
open scoped UpperHalfPlane MatrixGroups Manifold
open Filter Topology
namespace GlobalTheory.Sieg.DlogOne
namespace _root_.GlobalTheory.Sieg.DlogOne
theorem _root_.solution (n : ℤ) (z : ℂ) :
    _root_.GlobalTheory.Sieg.ee (n * z) = _root_.GlobalTheory.Sieg.ee z ^ n := by
  unfold _root_.GlobalTheory.Sieg.ee
  rw [← Complex.exp_int_mul]
  congr 1
  ring
end _root_.GlobalTheory.Sieg.DlogOne
end GlobalTheory.Sieg.DlogOne
