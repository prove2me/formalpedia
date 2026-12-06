-- Prove2me | solution 1 for GlobalTheory.RealLift.CharTrace.charUpq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:54:18.358831+00:00
-- url     : https://prove2.me/submissions/c2f866e4-2240-4537-8059-61da17703fea

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_82.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitaryStatement
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterMaximalCompactDetPowStatement
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotationStatement
import Definitions.hex_02.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForallStatement
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
import Theorems.hex_53.hex_a1.Thm_GlobalTheory_RealLift_CharTrace_det_diag
import Theorems.hex_15.hex_13.Thm_GlobalTheory_RealLift_CharTrace_diag_unit
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_RealLift_CharTrace_jm_conjTranspose
import Theorems.hex_13.hex_55.Thm_GlobalTheory_RealLift_CharTrace_jm_eq
import Theorems.hex_c4.hex_30.Thm_GlobalTheory_RealLift_CharTrace_ne_zero_add
import Theorems.hex_d8.hex_1f.Thm_GlobalTheory_RealLift_CharTrace_ne_zero_sub
import Theorems.hex_db.hex_77.Thm_GlobalTheory_RealLift_CharTrace_star_zeta
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_RealLift_OneParam_jm_mul_self
import Theorems.hex_48.hex_68.Thm_GlobalTheory_T_eq_zero_of_cayley_two_I_zpow_eq_one_forall
import Theorems.hex_30.hex_44.Thm_GlobalTheory_T_exists_polar_decomposition_indefiniteUnitary
import Theorems.hex_f8.hex_75.Thm_GlobalTheory_T_indefiniteUnitaryCharacter_eq_one_cayleyRotation
import Theorems.hex_12.hex_a3.Thm_GlobalTheory_T_indefiniteUnitaryCharacter_maximalCompact_det_pow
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.CharTrace
open scoped Matrix
open GlobalTheory.RealLift.OneParam
variable {R S : ℕ}
theorem solution : ∀ (R S : ℕ) (χ : Mat R S → ℂ),
    (∀ g h : Mat R S, gᴴ * Jm R S * g = Jm R S → hᴴ * Jm R S * h = Jm R S → χ (g * h) = χ g * χ h) →
    ContinuousOn χ {g : Mat R S | gᴴ * Jm R S * g = Jm R S} →
    (∀ g : Mat R S, gᴴ * Jm R S * g = Jm R S → χ g ≠ 0) →
    ∃ n : ℤ, ∀ g : Mat R S, gᴴ * Jm R S * g = Jm R S → χ g = g.det ^ n := by
  intro R S χ hmul hc hne
  obtain ⟨x, y, hxy⟩ := GlobalTheory.T.indefiniteUnitaryCharacter_maximalCompact_det_pow R S χ hmul hc hne
  have hJJ : Jm R S * Jm R S = 1 := jm_mul_self
  have h1 : χ 1 = 1 := by
    have e := hmul 1 1 (by simp) (by simp)
    rw [mul_one] at e
    exact mul_left_cancel₀ (hne 1 (by simp)) (e.symm.trans (mul_one _).symm)
  have hJU : (Jm R S)ᴴ * Jm R S * Jm R S = Jm R S := by rw [jm_conjTranspose, hJJ, Matrix.one_mul]
  have hχJ : χ (Jm R S) * χ (Jm R S) = 1 := by rw [← hmul _ _ hJU hJU, hJJ, h1]
  have memm : ∀ {g h : Mat R S}, gᴴ * Jm R S * g = Jm R S → hᴴ * Jm R S * h = Jm R S →
      (g * h)ᴴ * Jm R S * (g * h) = Jm R S := fun {g h} hg hh => by
    calc (g * h)ᴴ * Jm R S * (g * h) = hᴴ * (gᴴ * Jm R S * g) * h := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Jm R S := by rw [hg, hh]
  have blk : ∀ k : Mat R S, kᴴ * Jm R S * k = Jm R S → Jm R S * k = k * Jm R S →
      ∃ (a : Matrix (Fin R) (Fin R) ℂ) (d : Matrix (Fin S) (Fin S) ℂ), aᴴ * a = 1 ∧ dᴴ * d = 1 ∧
        k = Matrix.fromBlocks a 0 0 d := by
    intro k hkG hkJ
    obtain ⟨a, b, b', d, hmm⟩ : ∃ a b b' d, k = Matrix.fromBlocks a b b' d :=
      ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks k).symm⟩
    subst hmm
    rw [jm_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hkJ
    obtain ⟨-, e1, e2, -⟩ := hkJ
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one, add_zero, zero_add] at e1 e2
    have hb : b = 0 := by
      ext i j
      have : b i j = - b i j := congrFun (congrFun e1 i) j
      show b i j = 0
      linear_combination this / 2
    have hb' : b' = 0 := by
      ext i j
      have : - b' i j = b' i j := congrFun (congrFun e2 i) j
      show b' i j = 0
      linear_combination -this / 2
    subst hb hb'
    rw [jm_eq] at hkG
    have := hkG
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at this
    exact ⟨a, d, this.1, this.2, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ (a : Matrix (Fin R) (Fin R) ℂ) (d : Matrix (Fin S) (Fin S) ℂ),
      a.det ^ x * d.det ^ y = (a.det * d.det) ^ n := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR; exact ⟨y, fun a d => by simp [Matrix.det_isEmpty]⟩
    rcases Nat.eq_zero_or_pos S with hS | hS
    · subst hS; exact ⟨x, fun a d => by simp [Matrix.det_isEmpty]⟩
    have hxy' : x = y := by
      have h0 := GlobalTheory.T.eq_zero_of_cayley_two_I_zpow_eq_one_forall (x - y) (fun t => by
        have e := GlobalTheory.T.indefiniteUnitaryCharacter_eq_one_cayleyRotation R S χ hmul hc hne ⟨0, hR⟩ ⟨0, hS⟩ t
        have hu1 := diag_unit (⟨0, hR⟩ : Fin R) ((1 + 2 * Complex.I * t) / (1 - 2 * Complex.I * t)) (by
          rw [star_zeta]; field_simp [ne_zero_add t, ne_zero_sub t])
        have hu2 := diag_unit (⟨0, hS⟩ : Fin S) ((1 - 2 * Complex.I * t) / (1 + 2 * Complex.I * t)) (by
          rw [star_div₀]
          have e1 : star (1 - 2 * Complex.I * t) = 1 + 2 * Complex.I * t := by simp [Complex.ext_iff]
          have e2 : star (1 + 2 * Complex.I * t) = 1 - 2 * Complex.I * t := by simp [Complex.ext_iff]
          rw [e1, e2]; field_simp [ne_zero_add t, ne_zero_sub t])
        rw [hxy _ _ hu1 hu2, det_diag, det_diag] at e
        have hz : ((1 + 2 * Complex.I * t) / (1 - 2 * Complex.I * t)) ≠ 0 :=
          div_ne_zero (ne_zero_add t) (ne_zero_sub t)
        have einv : (1 - 2 * Complex.I * t) / (1 + 2 * Complex.I * t) = ((1 + 2 * Complex.I * t) / (1 - 2 * Complex.I * t))⁻¹ := by
          rw [inv_div]
        rw [einv, inv_zpow', ← zpow_add₀ hz] at e
        rw [sub_eq_add_neg]; exact e)
      omega
    subst hxy'
    exact ⟨x, fun a d => (mul_zpow _ _ _).symm⟩
  refine ⟨n, fun g hg => ?_⟩
  obtain ⟨k, q, hk1, hk2, hq1, hq2, rfl⟩ := GlobalTheory.T.exists_polar_decomposition_indefiniteUnitary R S g hg
  have hq : χ q * χ q = 1 := by
    have hJq : (Jm R S * q)ᴴ * Jm R S * (Jm R S * q) = Jm R S := memm hJU hq1
    have hJqJ := memm hJq hJU
    have e : χ (Jm R S * q * Jm R S * q) = χ (Jm R S) * χ q * χ (Jm R S) * χ q := by
      rw [hmul _ _ hJqJ hq1, hmul _ _ hJq hJU, hmul _ _ hJU hq1]
    rw [hq2, h1] at e
    calc χ q * χ q = (χ (Jm R S) * χ (Jm R S)) * (χ q * χ q) := by rw [hχJ, one_mul]
      _ = 1 := by rw [e]; ring
  have hdq : q.det * q.det = 1 := by
    have e := congrArg Matrix.det hq2
    have eJ := congrArg Matrix.det hJJ
    simp only [Matrix.det_mul, Matrix.det_one] at e eJ
    calc q.det * q.det = (Jm R S).det * (Jm R S).det * (q.det * q.det) := by rw [eJ, one_mul]
      _ = 1 := by rw [← e]; ring
  obtain ⟨a, d, ha, hd, rfl⟩ := blk k hk1 hk2
  rw [hmul _ _ (memm hk1 hq1) hq1, hmul _ _ hk1 hq1, mul_assoc, hq, mul_one, hxy a d ha hd, hn a d,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, mul_assoc, hdq, mul_one]
