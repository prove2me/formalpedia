-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paFact_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:31:03.404776+00:00
-- url     : https://prove2.me/submissions/80a01b51-c307-4865-ba6e-4e56b48e39ff

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (β : ι →₀ ℕ) (i : ι) (h : 1 ≤ β i) :
    (paFact β : ℂ) = (β i : ℂ) * paFact (β - Finsupp.single i 1) := by
  unfold paFact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : ∏ x ∈ Finset.univ.erase i, (β x).factorial =
      ∏ x ∈ Finset.univ.erase i, ((β - Finsupp.single i 1 : ι →₀ ℕ) x).factorial := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Finset.ne_of_mem_erase hx).symm, Nat.sub_zero]
  rw [e, Finsupp.tsub_apply, Finsupp.single_eq_same]
  obtain ⟨k, hk⟩ : ∃ k, β i = k + 1 := ⟨β i - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast; ring
end ReciprocityTheory.ChartRestriction.G.I2
