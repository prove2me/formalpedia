-- Prove2me | solution 2 for picardTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:49.002342+00:00
-- url     : https://prove2.me/submissions/2d34f8d7-271b-48b6-91bb-f1b8c0f4dabb

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
theorem solution (C : ℝ → 𝔸) (n : ℕ) (t : ℝ) :
    picardTerm C (n + 1) t = ∫ s in (0 : ℝ)..t, C s * picardTerm C n s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
