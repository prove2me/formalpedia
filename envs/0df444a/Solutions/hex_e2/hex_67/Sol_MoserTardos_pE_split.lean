-- Prove2me | solution 1 for MoserTardos.pE_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:12.500057+00:00
-- url     : https://prove2.me/submissions/60cbfe20-3675-45f6-9f15-6802564aff5a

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
theorem _root_.solution (p : κ → Prop) [DecidablePred p] (F : (κ → α) → ℝ) :
    pE Q F = ∑ a : ({k // p k} → α), ∑ b : ({k // ¬ p k} → α),
      ((∏ k : {k // p k}, Q k (a k)) * ∏ k : {k // ¬ p k}, Q k (b k)) *
        F ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b)) := by
  unfold pE pw
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => α)) _ _ fun T => ?_
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  congr 1
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun k => Q k (T k))).symm
end MoserTardos
