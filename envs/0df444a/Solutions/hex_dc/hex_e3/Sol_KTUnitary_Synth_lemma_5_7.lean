-- Prove2me | solution 1 for KTUnitary.Synth.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:01.70758+00:00
-- url     : https://prove2.me/submissions/efa4a006-1495-4de8-bfd3-e4bcddebebc3

import Mathlib
import Definitions.hex_88.hex_5f.Def_KTUnitary_Synth_vecNorm
import Definitions.hex_69.hex_bd.Def_KTUnitary_Synth_ancPad

open QAlgorithms.Complexity KTUnitary.Synth

theorem solution {n N : ℕ} (h : n ≤ N) (C : Matrix (Bits N) (Bits N) ℂ)
    (U : Matrix (Bits n) (Bits n) ℂ) (ε : ℝ)
    (hx : ∀ x : Bits n, vecNorm (C.mulVec (ancPad h (Pi.single x 1)) -
      ancPad h (U.mulVec (Pi.single x 1))) ≤ ε / Real.sqrt (2 ^ n))
    (ψ : Bits n → ℂ) (hψ : vecNorm ψ = 1) :
    vecNorm (C.mulVec (ancPad h ψ) - ancPad h (U.mulVec ψ)) ≤ ε := by
  let P : (Bits n → ℂ) →ₗ[ℂ] (Bits N → ℂ) :=
    { toFun := ancPad h
      map_add' := by
        intro v w
        funext z
        simp only [ancPad, Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c v
        funext z
        simp only [ancPad, Pi.smul_apply, RingHom.id_apply]
        split <;> simp }
  let D : (Bits n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Bits N) :=
    (WithLp.linearEquiv 2 ℂ (Bits N → ℂ)).symm.toLinearMap.comp
      (C.mulVecLin.comp P - P.comp U.mulVecLin)
  have hnorm (v : Bits n → ℂ) :
      vecNorm (C.mulVec (ancPad h v) - ancPad h (U.mulVec v)) = ‖D v‖ :=
    (EuclideanSpace.norm_eq (D v)).symm
  simp only [hnorm] at hx ⊢
  have hbound : 0 ≤ ε / Real.sqrt (2 ^ n) :=
    (norm_nonneg _).trans (hx (fun _ => false))
  have hsum : ∑ x, ‖ψ x‖ ≤ Real.sqrt (2 ^ n) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖ψ x‖) (fun _ => 1)
    unfold vecNorm at hψ
    rw [hψ] at hcs
    simpa [Bits, Fintype.card_fun] using hcs
  have hexp : ψ = ∑ x, ψ x • (Pi.single x 1 : Bits n → ℂ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hD : D ψ = ∑ x, ψ x • D (Pi.single x 1) := by
    simpa only [map_sum, map_smul] using congrArg D hexp
  rw [hD]
  calc
    _ ≤ ∑ x, ‖ψ x • D (Pi.single x 1)‖ := norm_sum_le _ _
    _ ≤ ∑ x, ‖ψ x‖ * (ε / Real.sqrt (2 ^ n)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hx x) (norm_nonneg _)
    _ = (∑ x, ‖ψ x‖) * (ε / Real.sqrt (2 ^ n)) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt (2 ^ n) * (ε / Real.sqrt (2 ^ n)) :=
      mul_le_mul_of_nonneg_right hsum hbound
    _ = ε := mul_div_cancel₀ _ (by positivity)
