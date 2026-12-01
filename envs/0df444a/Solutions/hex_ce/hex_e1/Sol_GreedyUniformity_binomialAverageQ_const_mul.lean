-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:58.937152+00:00
-- url     : https://prove2.me/submissions/0be148c2-2e0f-4a02-b157-3b7a16ac0017

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    (k : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    binomialAverageQ k (fun j => c * f j) =
      c * binomialAverageQ k f := by
  unfold binomialAverageQ
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) * (c * f j)) =
        c * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) * f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  ring
end GreedyUniformity
