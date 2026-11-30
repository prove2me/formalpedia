-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:00:56.804122+00:00
-- url     : https://prove2.me/submissions/61bfa943-4601-4950-b56e-97320169f7fd

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_21.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_entry_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k k' : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (_hk' : k' ∈ Kset ε) :
    adMat ε (k * k') = adMat ε k * adMat ε k' := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : IsPhys ε x
  · by_cases hy : IsPhys ε y
    · simp only [adMat, hx, hy, if_true]
      rw [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hz : IsPhys ε (u, v)
      · simp only [hz, if_true, star_mul']
        ring
      · simp only [hz, if_false, zero_mul]
        have hz' : ¬ (ε u = true ∧ ε v = false) := hz
        by_cases hu : ε u = true
        · have hv : ε v ≠ false := fun hv => hz' ⟨hu, hv⟩
          have : k x.2 v = 0 := kset_entry_zero hk (by rw [hx.2]; exact Ne.symm hv)
          simp [this]
        · have : k x.1 u = 0 := kset_entry_zero hk (by rw [hx.1]; exact Ne.symm hu)
          simp [this]
    · simp only [adMat, hx, hy, if_true, if_false]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      split_ifs <;> simp
  · simp only [adMat, hx, if_false, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end ReciprocityTheory.ChartRestriction.DS.TRGap
