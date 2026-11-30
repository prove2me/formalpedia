-- Prove2me | solution 1 for GlobalTheory.CsaCharpoly.injective_of_isSimpleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:41.442862+00:00
-- url     : https://prove2.me/submissions/f6cf75c0-0af9-4530-bdc3-2e1a741a7cdb

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier



set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CsaCharpoly
open Polynomial
namespace GlobalTheory.CsaCharpoly
theorem _root_.solution {R S : Type} [Ring R] [IsSimpleRing R] [Ring S] [Nontrivial S]
    (f : R →+* S) : Function.Injective f := by
  rcases eq_bot_or_eq_top (TwoSidedIdeal.ker f) with h | h
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have : x ∈ TwoSidedIdeal.ker f := (TwoSidedIdeal.mem_ker f).2 hx
    rw [h] at this
    simpa using this
  · exfalso
    have : (1 : R) ∈ TwoSidedIdeal.ker f := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
end GlobalTheory.CsaCharpoly
