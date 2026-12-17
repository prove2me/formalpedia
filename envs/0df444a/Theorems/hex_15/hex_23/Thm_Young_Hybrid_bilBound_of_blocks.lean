-- Prove2me | Theorems.hex_15.hex_23.Thm_Young_Hybrid_bilBound_of_blocks
-- name    : Young.Hybrid.bilBound_of_blocks
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:40.048484+00:00
-- url     : https://prove2.me/theorems/15232082-3388-59b1-b618-fd3249ff5959
-- title:
--   Localizing to blocks
-- statement:
--   **Localizing to blocks.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilBlocks`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilBlocks.lean#L217-L337

import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem Young.Hybrid.bilBound_of_blocks {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K) {T' : ℝ} (hT : 0 < T')
    (hvan : ∀ j₁ t₁ j₂ t₂, 2 * T' < |t₁ - t₂| → K j₁ t₁ j₂ t₂ = 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m₁ m₂ : ℤ, |m₁ - m₂| ≤ 4 → BilBound J₁ J₂ (blk T' m₁) (blk T' m₂) K B)
    (S₁ S₂ : Set ℝ) : BilBound J₁ J₂ S₁ S₂ K (9 * B) := by sorry
