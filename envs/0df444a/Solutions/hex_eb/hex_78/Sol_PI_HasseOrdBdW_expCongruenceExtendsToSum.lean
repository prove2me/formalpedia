-- Prove2me | solution 1 for PI.HasseOrdBdW.expCongruenceExtendsToSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:56.943129+00:00
-- url     : https://prove2.me/submissions/2b3b9efd-9f55-485a-89a2-650bf65c9eb8

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.HasseOrdBdW
theorem _root_.solution : S4 := by
  intro e vf vg d T n hvf h
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast Nat.zero_le e)
  have e1 : (T : EReal) * (d : EReal) = ((T * d : ℝ) : EReal) := by rw [EReal.coe_mul]; rfl
  have e2 : ((T + n : ℕ) : EReal) * (d : EReal) = ((((T + n : ℕ) : ℝ) * d : ℝ) : EReal) := by
    rw [EReal.coe_mul]; rfl
  rw [e1, e2]
  induction vf using EReal.rec with
  | bot => exact absurd rfl hvf
  | top =>
    have hg : vg = ⊤ := by
      rw [EReal.top_add_coe] at h
      exact top_le_iff.mp h
    rw [hg, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe a =>
    induction vg using EReal.rec with
    | bot =>
      rw [← EReal.coe_add] at h
      exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
    | top =>
      rw [EReal.top_sub_coe]
      exact le_top
    | coe b =>
      have h' : a + n * d ≤ b := by
        rw [← EReal.coe_add] at h
        exact EReal.coe_le_coe_iff.mp h
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      push_cast
      nlinarith
end PI.HasseOrdBdW
