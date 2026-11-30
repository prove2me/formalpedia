-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.logBound_recentred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:31.577141+00:00
-- url     : https://prove2.me/submissions/a7505e7e-7ebb-41b6-9932-9eae7cb5647a

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Definitions.hex_13.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBound
import Theorems.hex_f4.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_logBound_term_nonneg
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_lipschitz_uncentre
import Theorems.hex_d1.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_norm_fderiv_comp_uncentre
import Theorems.hex_5e.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_logBound_weight_le
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_subframe
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_d2.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_uncentre_self
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric
theorem _root_.solution : ∀ (n a₀ g r a : ℕ) (Λ : Type) [AddCommGroup Λ] (L : Flat.LogPeriods n a₀ g Λ) (U : Fin r → (Fin n → ℂ) → Fin g → ℂ) (t₀ : Fin n → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → (∀ k, DifferentiableOn ℂ (U k) (Metric.ball 0 1)) → LinearIndependent ℂ (fun k => U k 0) → (∀ i : Fin n, (i : ℕ) < a₀ → ((π.symm i : Fin n) : ℕ) < a ∧ t₀ (π.symm i) = 0) → ∃ ε c C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < c ∧ 0 < C ∧ ∀ t : Fin n → ℂ, ‖t - t₀‖ < ε → ‖t‖ < 1 → HodgeMetric.uncentre t₀ ρ π t ∈ Flat.punct n a₀ 1 → ((HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t))⁻¹ - (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef ∧ (((C * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - (HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t))⁻¹).PosSemidef ∧ ∀ p q, ‖fderiv ℝ (fun t' => HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t') p q) t‖ ≤ C * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) / 2) := by
  intro n a₀ g r a Λ _ L U t₀ π ρ hρ hρ1 hU hli hπ
  obtain ⟨ρ', c, C', hρ', hc, hC', hb⟩ :=
    GlobalTheory.CompanionTheory.Ar.Cusp.logBound_subframe n a₀ g r Λ L U (periodGram L U) hU hli (fun z i j => rfl)
  refine ⟨min ρ (ρ * ρ'), c, C' / ρ, lt_min hρ (mul_pos hρ hρ'), min_le_left _ _, hc, div_pos hC' hρ, ?_⟩
  intro t htε ht hpun
  have hzb : uncentre t₀ ρ π t ∈ Flat.punct n a₀ ρ' := by
    refine ⟨?_, hpun.2⟩
    have h1 := (lipschitz_uncentre t₀ hρ π).dist_le_mul t t₀
    rw [uncentre_self, Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le), dist_eq_norm t t₀] at h1
    have h2 : ‖t - t₀‖ < ρ * ρ' := lt_of_lt_of_le htε (min_le_right _ _)
    rw [Metric.mem_ball]
    calc dist (uncentre t₀ ρ π t) 0 ≤ ρ⁻¹ * ‖t - t₀‖ := h1
      _ < ρ⁻¹ * (ρ * ρ') := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hρ)
      _ = ρ' := by rw [← _root_.mul_assoc, inv_mul_cancel₀ hρ.ne', _root_.one_mul]
  obtain ⟨b1, b2, b3⟩ := hb _ hzb
  have hle := logBound_weight_le hρ hρ1 hπ ht hpun.2
  have hX'0 : 0 ≤ (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) := by
    refine add_nonneg (Real.exp_pos 1).le (Finset.sum_nonneg fun i _ => ?_)
    split_ifs
    · exact logBound_term_nonneg (norm_nonneg _) (lt_of_le_of_lt (norm_le_pi_norm t i) ht)
    · exact le_rfl
  have hS : (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) ≤ (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) := by linarith
  have hCρ : C' ≤ C' / ρ := le_div_self hC'.le hρ hρ1
  have hCC : C' * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) ≤ C' / ρ * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) :=
    (mul_le_mul_of_nonneg_left hS hC'.le).trans (mul_le_mul_of_nonneg_right hCρ hX'0)
  refine ⟨b1, ?_, ?_⟩
  · have hd : 0 ≤ C' / ρ * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) - C' * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) := by linarith
    have hsplit : (((C' / ρ * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) : ℝ)) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - (HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t))⁻¹ =
        ((((C' * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) : ℝ)) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - (HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t))⁻¹) +
          (((C' / ρ * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) - C' * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) : ℝ)) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [hsplit]
    exact b2.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hd))
  · intro p q
    calc ‖fderiv ℝ (fun t' => HodgeMetric.periodGram L U (HodgeMetric.uncentre t₀ ρ π t') p q) t‖
        ≤ ‖fderiv ℝ (fun w => periodGram L U w p q) (uncentre t₀ ρ π t)‖ * ρ⁻¹ :=
          norm_fderiv_comp_uncentre (fun w => periodGram L U w p q) t₀ hρ π t
      _ ≤ C' * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) / 2) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right (b3 p q) (inv_nonneg.mpr hρ.le)
      _ = C' * ρ⁻¹ * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a₀ then Real.log (1 / ‖uncentre t₀ ρ π t i‖ ^ 2) else 0) / 2) := by ring
      _ ≤ C' * ρ⁻¹ * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (mul_nonneg hC'.le (inv_nonneg.mpr hρ.le))
      _ = C' / ρ * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0) / 2) := by ring
end GlobalTheory.CompanionTheory.Ar.HodgeMetric
