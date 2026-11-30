-- Prove2me | solution 1 for SumsDifferences.CoupledForms.ent_P_mirror
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:20.283288+00:00
-- url     : https://prove2.me/submissions/a7f7c146-2355-4f96-9bf6-81ade55a1086

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_b7.hex_12.Thm_SumsDifferences_CoupledForms_ent_negMap
public import Theorems.hex_32.hex_6b.Thm_SumsDifferences_CoupledForms_margFst_mirror
public import Theorems.hex_7b.hex_c3.Thm_SumsDifferences_CoupledForms_margSnd_mirror

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (i j : ℕ) :
    ent (P (margFst (mirror Γ)) (margSnd (mirror Γ)) i j) = ent (P (margFst Γ) (margSnd Γ) j i) := by
  rw [margFst_mirror, margSnd_mirror]
  unfold P
  rw [← map_pow, ← map_pow, ← map_mul, ent_negMap, mul_comm]
end SumsDifferences.CoupledForms
