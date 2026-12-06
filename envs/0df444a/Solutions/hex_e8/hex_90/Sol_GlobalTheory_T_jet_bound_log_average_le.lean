-- Prove2me | solution 1 for GlobalTheory.T.jet_bound_log_average_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:21.301396+00:00
-- url     : https://prove2.me/submissions/3dd989e6-5e8f-46ea-9187-99f9feeefcfa

import Mathlib
import Definitions.hex_21.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLe
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_04.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLeStatement
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_jetBd_log_le_pt
import Theorems.hex_4f.hex_30.Thm_ReciprocityTheory_GeometryOfNumbersTheory_wma_sum_log_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
namespace GlobalTheory
theorem jetBd_log_mean_le : ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (ρ : (K →+* ℂ) → ℝ) (H : ℝ) (n' i : ℕ), 0 ≤ H → (∀ σ, 0 < ρ σ) → (∑ σ, (ρ σ ^ 2)⁻¹) / (Module.finrank ℚ K : ℝ) ≤ 14 * (1 + H + Real.log (Nat.factorial g)) → 1 ≤ n' → i ≤ n' → (∑ σ, Real.log (jetBd g (4 * n') i (ρ σ))) / (Module.finrank ℚ K : ℝ) ≤ (i : ℝ) / 2 * Real.log (Real.exp 1 * (4 * n') * n') + (1 / 2 + Real.log (Nat.factorial g) / 2 + (g / 2) * Real.log (4 * n') + g * ((Real.log (4 / Real.pi) + Real.log (15 + 14 * Real.log (Nat.factorial g))) / 2) + (g / 2) * Real.log (2 + H)) := by
  intro g K _ _ ρ H n' i hH hρ hmean hn hi
  have hcardN : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := NumberField.Embeddings.card K ℂ
  have hNpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  haveI : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.mp (hcardN ▸ hNpos)
  set N : ℝ := (Module.finrank ℚ K : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast hNpos
  set L : ℝ := Real.log (Nat.factorial g) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
  set C : ℝ := (i : ℝ) / 2 * Real.log (Real.exp 1 * (4 * n') * n') +
      (1 / 2 + L / 2 + (g / 2) * Real.log (4 * n') + g * (Real.log (4 / Real.pi) / 2)) with hC
  set t : (K →+* ℂ) → ℝ := fun σ => (ρ σ ^ 2)⁻¹ with ht
  have ht0 : ∀ σ, 0 ≤ t σ := fun σ => by simp only [ht]; positivity
  have hpt : ∀ σ, Real.log (jetBd g (4 * n') i (ρ σ)) ≤ C + (g / 2) * Real.log (1 + t σ) :=
    fun σ => jetBd_log_le_pt g n' i (ρ σ) (hρ σ) hn hi
  have hsum : ∑ σ, Real.log (jetBd g (4 * n') i (ρ σ)) ≤ N * C + (g / 2) * ∑ σ, Real.log (1 + t σ) := by
    refine (Finset.sum_le_sum fun σ _ => hpt σ).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcardN]
  have hjen := ReciprocityTheory.GeometryOfNumbersTheory.wma_sum_log_le t ht0
  rw [hcardN] at hjen
  have hlog : Real.log (1 + (∑ σ, t σ) / N) ≤ Real.log (15 + 14 * L) + Real.log (2 + H) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have h0 : 0 ≤ (∑ σ, t σ) / N := div_nonneg (Finset.sum_nonneg fun σ _ => ht0 σ) hN.le
    apply Real.log_le_log (by positivity)
    have : (∑ σ, t σ) / N ≤ 14 * (1 + H + L) := hmean
    nlinarith
  have hg : (0 : ℝ) ≤ g / 2 := by positivity
  have h3 : (g / 2 : ℝ) * ∑ σ, Real.log (1 + t σ) ≤ (g / 2) * (N * (Real.log (15 + 14 * L) + Real.log (2 + H))) := by
    apply mul_le_mul_of_nonneg_left _ hg
    exact hjen.trans (mul_le_mul_of_nonneg_left hlog hN.le)
  rw [div_le_iff₀ hN]
  have h4 := hsum.trans (add_le_add le_rfl h3)
  refine h4.trans (le_of_eq ?_)
  rw [hC]; ring
end GlobalTheory
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (ρ : (K →+* ℂ) → ℝ) (H : ℝ) (n' i : ℕ), 0 ≤ H → (∀ σ, 0 < ρ σ) → (∑ σ, (ρ σ ^ 2)⁻¹) / (Module.finrank ℚ K : ℝ) ≤ 14 * (1 + H + Real.log (Nat.factorial g)) → 1 ≤ n' → i ≤ n' → (∑ σ, Real.log (jetBd g (4 * n') i (ρ σ))) / (Module.finrank ℚ K : ℝ) ≤ (i : ℝ) / 2 * Real.log (Real.exp 1 * (4 * n') * n') + (1 / 2 + Real.log (Nat.factorial g) / 2 + (g / 2) * Real.log (4 * n') + g * ((Real.log (4 / Real.pi) + Real.log (15 + 14 * Real.log (Nat.factorial g))) / 2) + (g / 2) * Real.log (2 + H)) := by
  first | exact @GlobalTheory.jetBd_log_mean_le | exact GlobalTheory.jetBd_log_mean_le | (intros; apply GlobalTheory.jetBd_log_mean_le <;> assumption)
