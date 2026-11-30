-- Prove2me | solution 1 for CliqueCounting.card_transversalCliques_ge_of_isUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:08.776655+00:00
-- url     : https://prove2.me/submissions/d8b800bc-fa00-4ee5-9ed9-835587838c58

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Theorems.hex_9a.hex_cc.Thm_CliqueCounting_card_transversalCliques_ge

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution {r : ℕ} (s : Fin r → Finset α) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by
  refine card_transversalCliques_ge G s (η := min ε 1) (lt_min hε one_pos)
    (min_le_right _ _) hd
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hεd)
    ?_
  intro i j hij A hA B hB hA' hB'
  have h1 := hdens i j hij
  have h2 : (G.edgeDensity (s i) (s j) : ℝ) ≤ 1 := by exact_mod_cast edgeDensity_le_one _ _ _
  rw [min_eq_left (by linarith)] at hA' hB'
  have := hu i j hij hA hB (by rw [mul_comm]; exact hA') (by rw [mul_comm]; exact hB')
  rw [abs_sub_lt_iff] at this
  linarith
end CliqueCounting
