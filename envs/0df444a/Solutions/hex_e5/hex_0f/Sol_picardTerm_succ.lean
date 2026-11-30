-- Prove2me | solution 1 for picardTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:43:33.543136+00:00
-- url     : https://prove2.me/submissions/1696345d-7832-40c9-b601-7bcd14bbf374

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
theorem _root_.solution (C : ℝ → 𝔸) (n : ℕ) (t : ℝ) :
    picardTerm C (n + 1) t = ∫ s in (0 : ℝ)..t, C s * picardTerm C n s := rfl
