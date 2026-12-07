-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_negInvMod_spec_5fe515fda12b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:41.529689+00:00
-- url     : https://prove2.me/submissions/8e3822e4-d4e5-42a0-8efa-abdd8c03645f

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
theorem _root_.solution {p : ℕ} [Fact p.Prime] {j : ℕ} (h0 : 0 < j) (hj : j < p) :
    0 < negInvMod p j ∧ negInvMod p j < p ∧ p ∣ j * negInvMod p j + 1 ∧
      negInvMod p (negInvMod p j) = j := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hj0 : ((j : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd h0 hd
    omega
  have hcast : ((negInvMod p j : ℕ) : ZMod p) = -((j : ZMod p)⁻¹) := ZMod.natCast_zmod_val _
  refine ⟨?_, ZMod.val_lt _, ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero, negInvMod, Ne, ZMod.val_eq_zero, neg_eq_zero, inv_eq_zero]
    exact hj0
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hcast, mul_neg, mul_inv_cancel₀ hj0]
    ring
  · rw [negInvMod, hcast, inv_neg, neg_neg, inv_inv, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
