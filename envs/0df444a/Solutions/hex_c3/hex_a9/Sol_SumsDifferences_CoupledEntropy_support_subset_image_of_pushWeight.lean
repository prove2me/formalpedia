-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.support_subset_image_of_pushWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:46:47.61823+00:00
-- url     : https://prove2.me/submissions/ef571f8f-3718-43ef-8bb4-2fb93227d0e5

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {ι : Type*} {Ω : Finset ι} {p : ι → ℝ} {F : ι → G}
    {h : AddMonoidAlgebra ℝ G} (hw : ∀ z, pushWeight Ω p F z = h.coeff z) :
    h.coeff.support ⊆ Ω.image F := by
  intro z hz
  rw [Finsupp.mem_support_iff, ← hw z] at hz
  obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hiΩ, hiz⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image.mpr ⟨i, hiΩ, hiz⟩
end SumsDifferences.CoupledEntropy
