-- Prove2me | solution 1 for PositivityTheory.RL.genEx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:47.887315+00:00
-- url     : https://prove2.me/submissions/079d150a-0a6d-45ae-85c1-45cab1c6348e

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_a2.hex_02.Thm_PositivityTheory_RL_continuous_piInf
import Theorems.hex_d9.hex_05.Thm_PositivityTheory_RL_exists_gen_matrix
import Theorems.hex_a3.hex_ee.Thm_PositivityTheory_RL_frame_iff_smul
import Theorems.hex_9c.hex_21.Thm_PositivityTheory_RL_frame_inv
import Theorems.hex_1a.hex_c2.Thm_PositivityTheory_RL_map_form
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
theorem solution : GlobalTheory.RealLift.GenEx := by
  intro F E _ _ _ _ _ σ β _ _ R S τ J b C hcm hC γ hγ
  have key : ∀ w, ∃ Y : Mat R S, Y ∈ upq R S ∧ ∀ t : ℝ,
      ((γ (Multiplicative.ofAdd t)).1 : Matrix β β (AE F E)).map (piInf (τ w)) * C w =
        C w * NormedSpace.exp (t • Y) := fun w => by
    obtain ⟨C', h1, h2⟩ := frame_inv (hC w)
    let g : ℝ → Matrix β β ℂ := fun t => ((γ (Multiplicative.ofAdd t)).1 : Matrix β β (AE F E)).map (piInf (τ w))
    have hg : Continuous g :=
      ((Units.continuous_val.comp continuous_subtype_val).comp (hγ.1.comp continuous_ofAdd)).matrix_map
        (continuous_piInf (τ w))
    have hg0 : g 0 = 1 := by
      simp only [g, ofAdd_zero, map_one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have hgm : ∀ s t, g (s + t) = g s * g t := fun s t => by
      simp only [g, ofAdd_add, map_mul]
      exact Matrix.map_mul
    have hgC : ∀ t, g t * C w = C w * (C' * g t * C w) := fun t => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    obtain ⟨Y, hY, hA⟩ := exists_gen_matrix (fun t => C' * g t * C w)
      ((continuous_const.matrix_mul hg).matrix_mul continuous_const)
      (by rw [hg0, Matrix.mul_one, h2])
      (fun s t => by
        rw [hgm, Matrix.mul_assoc C' (g s), Matrix.mul_assoc C' (g s * C w), Matrix.mul_assoc (g s) (C w), ← hgC]
        simp only [Matrix.mul_assoc])
      (Jm R S) fun t => (frame_iff_smul (hC w) (hgC t)).1 (by
        rw [← map_form hcm]
        exact congrArg (fun X : Matrix β β (AE F E) => X.map (piInf (τ w))) (γ (Multiplicative.ofAdd t)).2)
    exact ⟨Y, hY, fun t => by rw [← hA t]; exact hgC t⟩
  choose Y hY hgen using key
  exact ⟨Y, hY, fun t w => hgen w t⟩
