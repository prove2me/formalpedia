-- Prove2me | solution 1 for ModelDimension.Near.Tend.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:39.294015+00:00
-- url     : https://prove2.me/submissions/d3c23ed6-76f8-478d-8da4-65ac2573683d

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
namespace Tend
theorem _root_.solution {a a' : (S →+* K) → K} {b b' : K} (h : Tend V ψ a b) (h' : Tend V ψ a' b') (hb : b' ≠ 0) :
    Tend V ψ (fun ψ' => a ψ' / a' ψ') (b / b') := by
  intro c hc
  have hvb : valV V b' ≠ 0 := valV_ne_zero hb
  obtain ⟨t, ht, hbt⟩ : ∃ t : K, t ≠ 0 ∧ valV V b * valV V t ≤ valV V c * valV V b' * valV V b' := by
    by_cases hb0 : b = 0
    · exact ⟨1, one_ne_zero, by rw [hb0, map_zero, zero_mul]; exact zero_le⟩
    · refine ⟨c * b' * b' / b, div_ne_zero (mul_ne_zero (mul_ne_zero hc hb) hb) hb0, le_of_eq ?_⟩
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1
      field_simp
  filter_upwards [h (c * b') (mul_ne_zero hc hb), h' b' hb, h' t ht] with ψ' h1 h2 h3
  have ha' : valV V (a' ψ') = valV V b' := Valuation.map_eq_of_sub_lt _ h2
  have ha'0 : a' ψ' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha'
    exact hvb ha'.symm
  have e : a ψ' / a' ψ' - b / b' = (a ψ' - b) / a' ψ' + -(b * (a' ψ' - b') / (a' ψ' * b')) := by
    field_simp
    ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_div₀, ha']
    have e3 : valV V c = valV V (c * b') / valV V b' := by
      rw [map_mul, mul_div_assoc, div_self hvb, mul_one]
    rw [e3]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.mpr hvb)).mpr h1
  · by_cases hb0 : b = 0
    · rw [hb0, zero_mul, zero_div, neg_zero, map_zero]
      exact zero_lt_iff.mpr (valV_ne_zero hc)
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, ha']
      have hpos : 0 < valV V b' * valV V b' := zero_lt_iff.mpr (mul_ne_zero hvb hvb)
      have e4 : valV V c = valV V c * valV V b' * valV V b' / (valV V b' * valV V b') := by
        rw [mul_assoc, mul_div_assoc, div_self (mul_ne_zero hvb hvb), mul_one]
      rw [e4]
      refine (div_lt_div_iff_of_pos_right hpos).mpr (lt_of_lt_of_le ?_ hbt)
      exact mul_lt_mul_of_pos_left h3 (zero_lt_iff.mpr (valV_ne_zero hb0))
end Tend
end ModelDimension.Near
