-- Prove2me | solution 1 for GlobalTheory.SplitTorus.keep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:39.237478+00:00
-- url     : https://prove2.me/submissions/5ed92916-4f09-46a9-9dd4-a5bee9081cd3

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_cd.hex_6e.Thm_GlobalTheory_SplitTorus_act
import Theorems.hex_09.hex_98.Thm_GlobalTheory_SplitTorus_bJ_twist
import Theorems.hex_61.hex_de.Thm_GlobalTheory_SplitTorus_conjT_eq
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem conj_mul_conj {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d d' : Fin n → ℂ)
    (hdd : ∀ a, d a * d' a = 1) : (P * diagonal d * P⁻¹) * (P * diagonal d' * P⁻¹) = 1 := by
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP)
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).1 hP)
  have h1 : diagonal d * diagonal d' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; exact hdd a
  calc _ = P * (diagonal d * (P⁻¹ * P) * diagonal d') * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hPiP, Matrix.mul_one, h1, Matrix.mul_one, hPPi]
end GlobalTheory.SplitTorus
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
    {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d d' : Fin n → ℂ) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1) (hd' : ∀ a, a ≠ p → a ≠ q → d' a = 1)
    (hdd : ∀ a, d a * d' a = 1) (M : Matrix (Fin n) (Fin n) ℂ) (hMd : M = P * diagonal d * P⁻¹)
    (hM : Mᴴ * Jm ε * M = Jm ε) (y : Fin n → ℂ) (hy : bJ ε (P *ᵥ Pi.single p 1) y = 0) :
    (∃ s : ℂ, M *ᵥ y = y + s • (P *ᵥ Pi.single p 1)) ∧
      ∃ s : ℂ, Mᴴ *ᵥ y = y + s • (P *ᵥ Pi.single p 1) := by
  constructor
  · exact ⟨_, by rw [hMd, act hP hpq hG d hd y, hy, mul_zero, zero_smul, add_zero]⟩
  · have hMN : M * (P * diagonal d' * P⁻¹) = 1 := hMd ▸ conj_mul_conj hP d d' hdd
    refine ⟨((d' q - 1) * bJ ε (P *ᵥ Pi.single p 1) (Jm ε *ᵥ y)) * c, ?_⟩
    rw [conjT_eq hM hMN, ← mulVec_mulVec, ← mulVec_mulVec, act hP hpq hG d' hd' (Jm ε *ᵥ y), hc,
      bJ_twist, hy, mul_zero, mul_zero, zero_smul, add_zero, mulVec_add, mulVec_smul, mulVec_smul,
      jm_jm_mulVec, jm_jm_mulVec, smul_smul]
