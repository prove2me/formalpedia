-- Prove2me | solution 1 for Montgomery.abs_ind_sub_ind_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:17:05.01971+00:00
-- url     : https://prove2.me/submissions/270347b8-2956-4052-b5ef-0e9585b3d310

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (P Q : Prop) [Decidable P] [Decidable Q] :
    |ind P - ind Q| ≤ ind (P ∨ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]
end Montgomery
