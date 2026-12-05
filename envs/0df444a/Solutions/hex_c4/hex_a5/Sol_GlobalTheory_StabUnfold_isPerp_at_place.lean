-- Prove2me | solution 1 for GlobalTheory.StabUnfold.isPerp_at_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:07.388818+00:00
-- url     : https://prove2.me/submissions/83d0a3ea-e87f-4c7c-9823-b3240049e7e9

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Theorems.hex_5e.hex_ea.Thm_GlobalTheory_StabUnfold_frame_inv_form
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_StabUnfold_ofReal_qEps_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabUnfold
theorem solution (I : AutInst) (D : Sib I) (s : Bool) (x : Fin I.n → I.E)
    (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf) (h : IsPerp D s x A xf) (v : InfinitePlace I.F) :
    qEps (I.ε v) (infVec I v x) = sgn ℝ s ∧
      star (infVec I v x) ᵥ* (Formalism.REAL.Jm (I.ε v) * infMat D v A) = 0 ∧
      (infMat D v A)ᴴ * Formalism.REAL.Jm (I.ε v) * infMat D v A = Formalism.REAL.Jm (D.ε v) := by
  obtain ⟨-, h1, h2, h3, -⟩ := h
  have hφ : ∀ a : I.E, I.φ v (star a) = star (I.φ v a) := fun a => I.cm.cmUnram.2.1 _ a
  have hF := frame_inv_form I v
  have hs : star (fun i => I.φ v (x i)) = fun i => I.φ v (star x i) := by
    funext i; simp [hφ]
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [ofReal_qEps_eq, infVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hF, hs]
    have := congrArg (I.φ v) h1
    have e : ((sgn ℝ s : ℝ) : ℂ) = I.φ v (sgn I.E s) := by
      unfold sgn; split_ifs <;> simp
    rw [e, ← this]
    simp [dotProduct, mulVec, map_sum]
  · rw [infVec, infMat, star_mulVec, vecMul_vecMul]
    have e : ((I.P v)⁻¹)ᴴ * (Formalism.REAL.Jm (I.ε v) * ((I.P v)⁻¹ * A.map (I.φ v) * D.P v))
        = (I.J * A).map (I.φ v) * D.P v := by
      rw [Matrix.map_mul, ← hF]; simp only [Matrix.mul_assoc]
    rw [e, ← vecMul_vecMul, hs]
    have e2 : (fun i => I.φ v (star x i)) ᵥ* (I.J * A).map (I.φ v) = 0 := by
      funext j
      have := congrArg (I.φ v) (congrFun h2 j)
      simpa [vecMul, dotProduct, map_sum] using this
    rw [e2, zero_vecMul]
  · rw [← D.P_spec v, ← h3, Matrix.map_mul, Matrix.map_mul, ← hF, infMat,
      Matrix.conjTranspose_map (I.φ v) hφ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
