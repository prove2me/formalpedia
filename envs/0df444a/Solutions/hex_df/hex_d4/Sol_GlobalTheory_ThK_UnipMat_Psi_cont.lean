-- Prove2me | solution 1 for GlobalTheory.ThK.UnipMat.Psi_cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:43.002911+00:00
-- url     : https://prove2.me/submissions/5b9d5584-448a-4668-8f3a-d595454aeae2

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_ed.hex_3c.Thm_GlobalTheory_ThK_UnipMat_cases3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
theorem solution {d₁ : ℕ} (J : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E) (H' : Plane E (d₁ + 2) d₁) :
    Continuous (Psi σ J H') := by
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) (AE F E)
  have hcA : Continuous (cA σ) := by
    have := IsModuleTopology.continuous_of_linearMap (R := AF F) (A := AE F E) (B := AE F E) (cA σ).toLinearMap
    simpa using this
  have hrv : Continuous fun p : (Fin d₁ → AE F E) × AE F E => rv σ J H' p.1 p.2 := by
    refine continuous_pi (cases3 ?_ (fun j => ?_) ?_)
    · simp only [rv, Matrix.cons_val_zero]; exact continuous_const
    · simp only [rv, Matrix.cons_val_succ, Fin.snoc_castSucc]
      exact continuous_const.sub ((hcA.comp ((continuous_apply j).comp continuous_fst)).mul continuous_const)
    · simp only [rv, Matrix.cons_val_succ, Fin.snoc_last]; exact continuous_snd
  have hq : Continuous fun p : (Fin d₁ → AE F E) × AE F E => Matrix.of (fun i k => qc σ J H' p.1 p.2 k i) := by
    refine continuous_matrix fun i => cases3 ?_ (fun j => ?_) ?_
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_zero]; exact continuous_const
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_succ, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_const.add (((continuous_apply j).comp
        (continuous_fst : Continuous fun p : (Fin d₁ → AE F E) × AE F E => p.1)).mul continuous_const)
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_succ, Fin.snoc_last]
      exact (continuous_apply i).comp (hrv.matrix_vecMul continuous_const)
  exact hq.matrix_mul continuous_const
