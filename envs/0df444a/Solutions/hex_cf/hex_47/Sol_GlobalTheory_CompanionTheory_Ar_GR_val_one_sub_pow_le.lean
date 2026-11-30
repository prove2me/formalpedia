-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.val_one_sub_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:59.822154+00:00
-- url     : https://prove2.me/submissions/e8bfffc8-4b15-44a1-a364-b9739be4a0a9

import Mathlib
import Definitions.hex_0d.hex_e7.Def_ReciprocityTheory_DualLattices_SumInvMulTrace
import Definitions.hex_5b.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardLe
import Definitions.hex_4f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmuller

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
namespace GlobalTheory.CompanionTheory.Ar.GR
theorem _root_.solution {K : Type} [Field K] (v : Valuation K NNReal) {x : K} (hx : v x = 1)
    (i : ℕ) : v (1 - x ^ i) ≤ v (1 - x) := by
  have h : 1 - x ^ i = (1 - x) * ∑ j ∈ Finset.range i, x ^ j := (mul_neg_geom_sum x i).symm
  rw [h, map_mul]
  refine mul_le_of_le_one_right' ?_
  exact v.map_sum_le (fun j _ => by rw [map_pow, hx, one_pow])
end GlobalTheory.CompanionTheory.Ar.GR
