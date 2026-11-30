-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_concave_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:36:17.96158+00:00
-- url     : https://prove2.me/submissions/d55efe67-041b-467c-b3f8-eed1121e5a29

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Theorems.hex_67.hex_2b.Thm_SumsDifferences_CoupledEntropy_ent_madiman


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {α β : AddMonoidAlgebra ℝ G} (hα : IsLaw α) (hβ : IsLaw β) :
    ent (α * α * β) + ent β ≤ 2 * ent (α * β) := by
  have h := ent_madiman hα hβ hα
  rw [show α * β * α = α * α * β by ring, show β * α = α * β by ring] at h
  linarith
end SumsDifferences.CoupledEntropy
