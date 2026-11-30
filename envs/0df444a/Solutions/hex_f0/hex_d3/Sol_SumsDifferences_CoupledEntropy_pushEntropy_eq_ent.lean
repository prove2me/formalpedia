-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushEntropy_eq_ent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:49:41.758646+00:00
-- url     : https://prove2.me/submissions/ab942b09-db54-45e1-8a04-bdb3c4cfafce

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_88.hex_c3.Thm_SumsDifferences_CoupledEntropy_entropy_eq_ent_of_subset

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
    pushEntropy Ω p F = ent h := by
  have hsub : h.coeff.support ⊆ Ω.image F := by
    intro z hz
    rw [Finsupp.mem_support_iff, ← hw z] at hz
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨hiΩ, hiz⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_image.mpr ⟨i, hiΩ, hiz⟩
  rw [← entropy_eq_ent_of_subset hsub]
  simp only [pushEntropy, entropy]
  exact Finset.sum_congr rfl fun z _ => by rw [hw z]
end SumsDifferences.CoupledEntropy
