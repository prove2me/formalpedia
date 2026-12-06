-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.matrixUnits_mem_radical
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:38.095989+00:00
-- url     : https://prove2.me/submissions/15e43611-fe85-4cf4-817a-4a4f28a4ed6c

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_6e.hex_cd.Thm_GlobalTheory_UnipRadUnit_RadCond_neg
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_UnipRadUnit_decomp
import Theorems.hex_85.hex_86.Thm_GlobalTheory_UnipRadUnit_radCond_col
import Theorems.hex_4c.hex_c7.Thm_GlobalTheory_UnipRadUnit_radCond_row
import Theorems.hex_68.hex_97.Thm_GlobalTheory_UnipRadUnit_single_eq_vecMulVec
import Theorems.hex_e5.hex_01.Thm_GlobalTheory_UnipRadUnit_theta_vecMulVec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a) (h : 0 < a), IsIsoFlag ε j W → j ⟨0, h⟩ = 1 → ∀ (P : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) (c : ℂ), IsUnit P → p ≠ q → P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩ → P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) → (∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) → (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) → (∀ b, b ≠ p → ∃ X X' : Matrix (Fin n) (Fin n) ℂ, X ∈ lieSet ε ∧ X' ∈ lieSet ε ∧ (∀ t, expG ε X t ∈ flagN ε W) ∧ (∀ t, expG ε X' t ∈ flagN ε W) ∧ P * Matrix.single p b 1 * P⁻¹ = X + Complex.I • X') ∧ ∀ b, b ≠ q → ∃ X X' : Matrix (Fin n) (Fin n) ℂ, X ∈ lieSet ε ∧ X' ∈ lieSet ε ∧ (∀ t, expG ε X t ∈ flagN ε W) ∧ (∀ t, expG ε X' t ∈ flagN ε W) ∧ P * Matrix.single b q 1 * P⁻¹ = X + Complex.I • X' := by
  intro n ε a j W h hW hj P p q c hP hpq hp hq hG
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  set e := P *ᵥ Pi.single p 1 with he_def
  have hPe : P⁻¹ *ᵥ e = Pi.single p 1 := by rw [he_def, mulVec_mulVec, hPP, one_mulVec]
  have he0 : e ≠ 0 := by
    intro h0
    have h1 := congrFun hPe p
    rw [h0, mulVec_zero] at h1
    simp at h1
  have hGp : ∀ k, (Pᴴ * Jm ε * P) p k = if k = q then 1 else 0 := by
    intro k
    rw [hG p k (Or.inl rfl)]
    by_cases hk : k = q <;> simp [hk, hpq]
  have hf : ∀ y, star e ⬝ᵥ (Jm ε *ᵥ y) = (P⁻¹ *ᵥ y) q := by
    intro y
    have hy : y = P *ᵥ (P⁻¹ *ᵥ y) := by rw [mulVec_mulVec, hPP', one_mulVec]
    conv_lhs => rw [hy]
    rw [he_def, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    generalize P⁻¹ *ᵥ y = v
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hGp]
  have hfe : star e ⬝ᵥ (Jm ε *ᵥ e) = 0 := by
    rw [hf, hPe]; simp [hpq.symm]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hZ : P * Matrix.single p b 1 * P⁻¹ = vecMulVec e (Pi.single b 1 ᵥ* P⁻¹) := by
      rw [single_eq_vecMulVec, mul_vecMulVec, vecMulVec_mul]
    have hre : (Pi.single b 1 ᵥ* P⁻¹) ⬝ᵥ e = 0 := by
      rw [← dotProduct_mulVec, hPe]; simp [hb]
    have h1 := radCond_col hfe _ hre
    have h2 : RadCond ε e (theta ε (vecMulVec e (Pi.single b 1 ᵥ* P⁻¹))) := by
      rw [theta_vecMulVec]
      refine (radCond_row hfe _ ?_).neg
      rw [mulVec_mulVec, Jm_mul_self, one_mulVec, star_dotProduct, star_star, hre, star_zero]
    rw [hZ]
    exact decomp h hW hj hp he0 h1 h2
  · have hZ : P * Matrix.single b q 1 * P⁻¹ = vecMulVec (P *ᵥ Pi.single b 1) (Pi.single q 1 ᵥ* P⁻¹) := by
      rw [single_eq_vecMulVec, mul_vecMulVec, vecMulVec_mul]
    have hs : Pi.single q 1 ᵥ* P⁻¹ = star e ᵥ* Jm ε := by
      funext k
      have h1 := hf (Pi.single k 1)
      rw [dotProduct_mulVec] at h1
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.single_apply] using h1.symm
    have hv : star e ⬝ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single b 1)) = 0 := by
      rw [hf, mulVec_mulVec, hPP, one_mulVec]; simp [hb]
    have h1 := radCond_row hfe _ hv
    have h2 : RadCond ε e (theta ε (vecMulVec (P *ᵥ Pi.single b 1) (star e ᵥ* Jm ε))) := by
      rw [theta_vecMulVec, star_vecMul, Jm_conjTranspose, star_star, mulVec_mulVec, Jm_mul_self, one_mulVec]
      refine (radCond_col hfe _ ?_).neg
      rw [← dotProduct_mulVec, star_dotProduct, star_mulVec, Jm_conjTranspose, ← dotProduct_mulVec, hv,
        star_zero]
    rw [hZ, hs]
    exact decomp h hW hj hp he0 h1 h2
