-- Prove2me | solution 1 for SumsDifferences.pushWeight_productLaw_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:16.499872+00:00
-- url     : https://prove2.me/submissions/b2d1b8e2-621b-4c38-8832-c8be62cc363c

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] [DecidableEq β] (Ω : Finset ι) (Λ : Finset ν)
    (p : ι → ℝ) (r : ν → ℝ) (f : ι → α) (g : ν → β) (a : α) (b : β) :
    pushWeight (Ω ×ˢ Λ) (productLaw p r) (fun z => (f z.1, g z.2)) (a, b)
      = pushWeight Ω p f a * pushWeight Λ r g b := by
  classical
  simp only [pushWeight, productLaw]
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
  tauto
end SumsDifferences
