-- Prove2me | solution 1 for Hadamard.OrderOne.differentiableOn_tprod_weierstrass_E_one_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:12:40.313798+00:00
-- url     : https://prove2.me/submissions/3043bf83-e3a3-469b-a42b-24e987e3629e

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Theorems.hex_6b.hex_50.Thm_Hadamard_OrderOne_hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_a6.hex_aa.Thm_Hadamard_weierstrass_E_differentiable
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2)) :
    DifferentiableOn ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) (Set.univ : Set ℂ) := by
  classical
  have hprod :
      HasProdLocallyUniformlyOn (fun i (w : ℂ) => weierstrass_E 1 (w / z i))
        (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq (z := z) hz0 h
  have hseq :
      TendstoLocallyUniformlyOn
        (fun s (w : ℂ) => ∏ i ∈ s, weierstrass_E 1 (w / z i))
        (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i))
        (atTop : Filter (Finset ι)) (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using hprod
  have hdiff :
      ∀ᶠ s in (atTop : Filter (Finset ι)),
        DifferentiableOn ℂ
          (fun w : ℂ => ∏ i ∈ s, weierstrass_E 1 (w / z i))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hfun :
        DifferentiableOn ℂ
          (∏ i ∈ s, (fun w : ℂ => weierstrass_E 1 (w / z i)))
          (Set.univ : Set ℂ) := by
      refine DifferentiableOn.finsetProd (𝕜 := ℂ) (𝔸' := ℂ) ?_
      intro i hi
      have hE : Differentiable ℂ (weierstrass_E 1) := weierstrass_E_differentiable 1
      have hdiv : Differentiable ℂ (fun w : ℂ => w / z i) := by fun_prop
      exact (hE.comp hdiv).differentiableOn
    simpa [Finset.prod_fn] using hfun
  simpa using hseq.differentiableOn hdiff isOpen_univ
end Hadamard.OrderOne
