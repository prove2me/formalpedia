-- Prove2me | solution 1 for MoserTardos.sum_prod_subtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:12.963452+00:00
-- url     : https://prove2.me/submissions/8e5bcc2e-142a-4ede-bf54-155520d5ecbf

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
namespace MoserTardos
theorem _root_.solution (hQ : IsPMF Q) (p : κ → Prop) [DecidablePred p] :
    ∑ a : ({k // p k} → α), ∏ k : {k // p k}, Q k (a k) = 1 := by
  rw [← Fintype.prod_sum (fun (k : {k // p k}) (x : α) => Q k x)]
  exact prod_eq_one fun k _ => hQ.2 k
end MoserTardos
