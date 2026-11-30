-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.cont_Phi
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:27:30.23504+00:00
-- url     : https://prove2.me/submissions/31f9add1-9da1-4ed5-bd5e-fcb88011808d

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Continuous (Phi (k := k) (r := r) z)  := by
  unfold Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.Phi
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  have key : Continuous fun p : (Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ) × Mt k r =>
      Formalism.FourierDecayAlt.C2.tauM k r z (Formalism.FourierDecayAlt.G.upper p.1) * Matrix.of p.2 := by
    have htau : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
        Formalism.FourierDecayAlt.C2.tauM k r z (Formalism.FourierDecayAlt.G.upper u) := by
      have hu : ∀ i j, Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Formalism.FourierDecayAlt.G.upper u i j := by
        intro i j
        unfold Formalism.FourierDecayAlt.G.upper Formalism.FourierDecayAlt.G.strictUpper
        simp only [Matrix.add_apply, Matrix.of_apply]
        refine continuous_const.add ?_
        by_cases h : i < j
        · simp only [dif_pos h]; exact continuous_apply _
        · simp only [dif_neg h]; exact continuous_const
      have hU : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Formalism.FourierDecayAlt.G.upper u :=
        continuous_matrix hu
      have hxi : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
          Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r)) := by
        refine continuous_pi (fun i => ?_)
        unfold Formalism.FourierDecayAlt.C2.xiV
        by_cases h : i.val < r
        · simp only [dif_pos h]; exact hu _ _
        · simp only [dif_neg h]; exact continuous_const
      have hsub : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
          (Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc :=
        hU.matrix_submatrix _ _
      have hdet : ∀ u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ,
          ((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc).det = 1 := by
        intro u
        have z : ∀ i j : Fin r, j ≤ i → ((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc) i j = (if i = j then 1 else 0) := by
          intro i j h
          rw [Matrix.submatrix_apply]
          unfold Formalism.FourierDecayAlt.G.upper Formalism.FourierDecayAlt.G.strictUpper
          rw [Matrix.add_apply, Matrix.of_apply, dif_neg (not_lt.2 (Fin.castSucc_le_castSucc_iff.2 h)), add_zero, Matrix.one_apply]
          simp only [Fin.castSucc_inj]
        rw [Matrix.det_of_upperTriangular (fun i j (h : j < i) => by rw [z i j h.le, if_neg h.ne'])]
        exact Finset.prod_eq_one (fun i _ => by rw [z i i le_rfl, if_pos rfl])
      have hinv : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
          (((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc)ᴴ)⁻¹ := by
        have e : (fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
            (((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc)ᴴ)⁻¹)
            = fun u => (((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc)ᴴ).adjugate := by
          funext u
          rw [Matrix.inv_def, Matrix.det_conjTranspose, hdet u, star_one, Ring.inverse_one, one_smul]
        rw [e]
        exact hsub.matrix_conjTranspose.matrix_adjugate
      have hmx : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
          Formalism.FourierDecayAlt.C2.mX k r ((Formalism.FourierDecayAlt.G.upper u).submatrix Fin.castSucc Fin.castSucc) := by
        refine continuous_pi (fun i => continuous_pi (fun j => ?_))
        unfold Formalism.FourierDecayAlt.C2.mX
        by_cases hi : i.val < r
        · simp only [dif_pos hi]
          by_cases hj : j.val < r
          · simp only [dif_pos hj]; exact hu _ _
          · simp only [dif_neg hj]; exact continuous_const
        · simp only [dif_neg hi]
          by_cases hi' : r + k < i.val
          · simp only [dif_pos hi']
            by_cases hj' : r + k < j.val
            · simp only [dif_pos hj']; exact hinv.matrix_elem _ _
            · simp only [dif_neg hj']; exact continuous_const
          · simp only [dif_neg hi']; exact continuous_const
      have htau : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
          Formalism.FourierDecayAlt.C2.tauM k r z (Formalism.FourierDecayAlt.G.upper u) := by
        unfold Formalism.FourierDecayAlt.C2.tauM Formalism.FourierDecayAlt.C2.nEich
        have hV : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Matrix.mulVec (Hpk k r)
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))) :=
          continuous_const.matrix_mulVec hxi
        have h1 : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Matrix.vecMulVec
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r)))
            (star (Matrix.mulVec (Hpk k r) z)) := hxi.matrix_vecMulVec continuous_const
        have h2 : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Matrix.vecMulVec z (star (Matrix.mulVec (Hpk k r)
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))))) :=
          continuous_const.matrix_vecMulVec hV.star
        have h3 : Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ => Matrix.vecMulVec
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))) (star (Matrix.mulVec (Hpk k r)
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))))) :=
          hxi.matrix_vecMulVec hV.star
        have h4 := (h1.neg.add h2).add (h3.const_smul (1/2 : ℂ))
        have key : ∀ c : ℂ, Continuous fun u : Formalism.FourierDecayAlt.G.UT (r + 1) → ℂ =>
            (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) + c • (-(Matrix.vecMulVec
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r)))
            (star (Matrix.mulVec (Hpk k r) z))) + Matrix.vecMulVec z (star (Matrix.mulVec (Hpk k r)
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))))) +
            (1/2 : ℂ) • Matrix.vecMulVec (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r))) (star (Matrix.mulVec (Hpk k r)
            (Formalism.FourierDecayAlt.C2.xiV k r (fun a => Formalism.FourierDecayAlt.G.upper u a.castSucc (Fin.last r)))))) :=
          fun c => continuous_const.add (h4.const_smul c)
        exact (key _).matrix_mul hmx

      exact htau
    exact (htau.comp continuous_fst).matrix_mul (continuous_matrix fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  exact key.matrix_elem i j

