-- Prove2me | solution 1 for NUS.Bernoulli.expect_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:48:20.617469+00:00
-- url     : https://prove2.me/submissions/886b920d-ad76-431f-9872-8ad825558148

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_07.hex_30.Thm_NUS_Bernoulli_wt_merge

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (p : ι → Prop) [DecidablePred p] (F : (ι → Bool) → ℝ) :
    expect θ F = expect θ (fun a : {i // p i} → Bool =>
      expect θ (fun b : {i // ¬ p i} → Bool => F (merge p a b))) := by
  unfold expect
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
    (fun ω => wt θ ω * F ω)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (a, b) = merge p a b := rfl
  rw [hm, wt_merge]
  ring
end NUS.Bernoulli
