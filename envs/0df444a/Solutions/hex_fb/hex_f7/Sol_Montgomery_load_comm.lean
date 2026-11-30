-- Prove2me | solution 1 for Montgomery.load_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:59:25.138711+00:00
-- url     : https://prove2.me/submissions/ef7aa973-f465-4f48-bf8e-bcf0cad35eac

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
theorem _root_.solution (ψ : Finset V → ℝ) (p q : V) :
    load r G ψ p q = load r G ψ q p := by
  simp only [load, and_comm]
end Montgomery
