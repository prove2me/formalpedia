-- Prove2me | solution 1 for Montgomery.load_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:47.58852+00:00
-- url     : https://prove2.me/submissions/0e90c720-1b88-454c-a75f-9820a35a384d

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (c : ℝ) (ψ : Finset V → ℝ) (p q : V) :
    load r G (c • ψ) p q = c * load r G ψ p q := by
  simp [load, mul_sum]
end Montgomery
