-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.GN.key
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:24:11.992761+00:00
-- url     : https://prove2.me/submissions/f838b881-1088-48bb-afb1-7f0bfb628c3f

import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN

section
variable {E : Type} [Field E] [StarRing E]

theorem aux_last {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E) (x : E)
    (h : Z *ᵥ v = Pi.single (Fin.last r) x) :
    det Z * v (Fin.last r) = det (Z.submatrix Fin.castSucc Fin.castSucc) * x := by
  have h1 : Z.adjugate *ᵥ (Z *ᵥ v) = det Z • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 (Fin.last r)
  rw [h, Matrix.mulVec_single] at h2
  have e0 : (MulOpposite.op x • Z.adjugate.col (Fin.last r)) (Fin.last r) = Z.adjugate (Fin.last r) (Fin.last r) * x := rfl
  have e1 : (Z.det • v) (Fin.last r) = Z.det * v (Fin.last r) := rfl
  rw [e0, e1] at h2
  rw [← h2]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
  have : ((-1 : E)) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
  rw [this, one_mul]

theorem aux_vz {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E)
    (h : Z *ᵥ v = 0) (hl : v (Fin.last r) = 0)
    (hd : det Z ≠ 0 ∨ det (Z.submatrix Fin.castSucc Fin.castSucc) ≠ 0) : v = 0 := by
  rcases hd with hd | hd
  · exact Matrix.eq_zero_of_mulVec_eq_zero hd h
  · have h1 : (Z.submatrix Fin.castSucc Fin.castSucc) *ᵥ (v ∘ Fin.castSucc) = 0 := by
      funext i
      have := congrFun h i.castSucc
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      rw [Fin.sum_univ_castSucc, hl, mul_zero, add_zero] at this
      exact this
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hd h1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · exact hl
    · intro i; exact congrFun h2 i

theorem aux_key {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c c' : Fin (r + 1) → E)
    (h1 : Z *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)))
    (h2 : Zᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)))
    (hG : det Z * star (det Z) - T * T' * (det (Z.submatrix Fin.castSucc Fin.castSucc) *
      star (det (Z.submatrix Fin.castSucc Fin.castSucc))) ≠ 0) : c = 0 ∧ c' = 0 := by
  have a := aux_last Z c' _ h1
  have b := aux_last Zᴴ c _ h2
  rw [Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose] at b
  set D := det Z with hD
  set M := det (Z.submatrix Fin.castSucc Fin.castSucc) with hM
  have e1 : c (Fin.last r) = 0 := by
    have : (D * star D - T * T' * (M * star M)) * c (Fin.last r) = 0 := by
      linear_combination D * b + T' * star M * a
    exact (mul_eq_zero.mp this).resolve_left hG
  have e2 : c' (Fin.last r) = 0 := by
    have : (D * star D - T * T' * (M * star M)) * c' (Fin.last r) = 0 := by
      linear_combination star D * a + T * M * b
    exact (mul_eq_zero.mp this).resolve_left hG
  have hd : D ≠ 0 ∨ M ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hG
    rw [hc.1, hc.2]; ring
  rw [e1, mul_zero, Pi.single_zero] at h1
  rw [e2, mul_zero, Pi.single_zero] at h2
  refine ⟨aux_vz Zᴴ c h2 e1 ?_, aux_vz Z c' h1 e2 hd⟩
  rcases hd with hd | hd
  · left; rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hd
  · right; rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]; exact star_ne_zero.mpr hd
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
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c c' : Fin (r + 1) → E)
    (h1 : Z *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)))
    (h2 : Zᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)))
    (hG : det Z * star (det Z) - T * T' * (det (Z.submatrix Fin.castSucc Fin.castSucc) *
      star (det (Z.submatrix Fin.castSucc Fin.castSucc))) ≠ 0) : c = 0 ∧ c' = 0  := by
  exact aux_key Z T T' c c' h1 h2 hG

