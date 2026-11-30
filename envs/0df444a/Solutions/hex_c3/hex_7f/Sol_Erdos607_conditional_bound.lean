-- Prove2me | solution 1 for Erdos607.conditional_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:49:41.516826+00:00
-- url     : https://prove2.me/submissions/461547ed-6f76-41c5-b3ab-6b7d958c6914

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
public import Theorems.hex_25.hex_09.Thm_Erdos607_reduction_le

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution
    (hCPR : ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ))) :
    ∃ c2 > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P }
      < Real.exp (c2 * Real.sqrt (n : ℝ)) := by
  obtain ⟨c2, hc2, hbound⟩ := hCPR
  refine ⟨c2, hc2, fun n hn2 => ?_⟩
  have hset : { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P } = achievable n := by
    ext S
    simp [achievable]
  have h1 : Set.ncard { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P } = (achievable n).ncard := by
    simp [hset]
  have h2 : (achievable n).ncard ≤ (pbdProfileSets n).card := reduction_le n
  have h3 : (pbdProfileSets n).card < Real.exp (c2 * Real.sqrt (n : ℝ)) := hbound n hn2
  have h4 : (achievable n).ncard < Real.exp (c2 * Real.sqrt (n : ℝ)) := by
    have h2' : (↑(achievable n).ncard : ℝ) ≤ (↑(pbdProfileSets n).card : ℝ) := by
      exact_mod_cast h2
    exact lt_of_le_of_lt h2' h3
  simpa [h1] using h4
end Erdos607
