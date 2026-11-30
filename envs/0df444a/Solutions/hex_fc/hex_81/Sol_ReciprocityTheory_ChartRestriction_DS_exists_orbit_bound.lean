-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_orbit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:00:13.953069+00:00
-- url     : https://prove2.me/submissions/a79c6fe9-ee5a-40cb-98b0-c6985eeab851

import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_11.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Series
import Definitions.hex_cb.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Growth
import Definitions.hex_75.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_NcBound
import Definitions.hex_b8.hex_e4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Analytic
import Theorems.hex_18.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_exists_sum_nc_norm_sq_le
import Theorems.hex_b0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_genSub_eq_iSup_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono
import Theorems.hex_52.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_norm_actM_pow_le
import Theorems.hex_cf.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_summable_prod_mul_pow_div_factorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inP ε X) {v : D} (hv : v ∈ genSub E V) :
    ∃ a : ℕ → ℝ, (∀ m, ‖((((actM E X) ^ m) v : D) : H)‖ ≤ a m) ∧ (∀ m, 0 ≤ a m) ∧
      ∀ r : ℝ, 0 ≤ r → r * (√2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2)) < 1 →
        Summable fun m : ℕ => a m * r ^ m / (m.factorial : ℝ) := by
  have hE := hD.glRep
  have hU := isInfUnitary_of_isDerivedOn hσ hD
  obtain ⟨R, hR0, hR⟩ := exists_sum_nc_norm_sq_le ε hE hU hVf hVK hc
  set d : ℝ := nsq (rhoC ε) + c
  have hR' : ∀ k : ℕ, ∀ x ∈ layer ε E V k,
      ∑ a, ∑ b ∈ univ.filter (fun b => ε a ≠ ε b), ‖E a b x‖ ^ 2 ≤ ((R + √2 * k) ^ 2 - d) * ‖x‖ ^ 2 := by
    intro k x hx
    have := hR k x hx
    simpa only [d, sub_sub] using this
  rw [genSub_eq_iSup_layer hE hVK, Submodule.mem_iSup_of_directed _ (show Monotone (layer ε E V) from fun _ _ h => layer_mono h).directed_le] at hv
  obtain ⟨k, hk⟩ := hv
  set S : ℝ := √(∑ a, ∑ b, ‖X a b‖ ^ 2)
  set A : ℝ := R + √(max 0 (-d))
  have hA : 0 ≤ A := add_nonneg hR0 (Real.sqrt_nonneg _)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨fun m => S ^ m * (∏ l ∈ range m, (A + √2 * ((k : ℝ) + l))) * ‖v‖, ?_, ?_, ?_⟩
  · intro m
    have := norm_actM_pow_le hE hVK hR0 hR' hX k hk m
    simpa only [Submodule.coe_norm] using this
  · intro m
    refine mul_nonneg (mul_nonneg (pow_nonneg hS _) ?_) (norm_nonneg _)
    exact prod_nonneg fun l _ => add_nonneg hA (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  · intro r hr hrS
    have h1 := summable_prod_mul_pow_div_factorial hA (Real.sqrt_nonneg 2) (mul_nonneg hr hS)
      (by nlinarith) k
    have h2 := h1.mul_left ‖v‖
    refine h2.congr fun m => ?_
    rw [mul_pow]
    ring
end ReciprocityTheory.ChartRestriction.DS
