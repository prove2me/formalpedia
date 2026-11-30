-- Prove2me | solution 1 for SumsDifferences.condEntropy_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:55.521254+00:00
-- url     : https://prove2.me/submissions/54229505-36ee-4085-8bf1-9b8e600d1da2

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_52.hex_a1.Thm_SumsDifferences_pushEntropy_pair_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) :
    condEntropy s p f g ≤ pushEntropy s p f := by
  have := pushEntropy_pair_le hp hsum f g
  simp only [condEntropy]
  linarith
end SumsDifferences
