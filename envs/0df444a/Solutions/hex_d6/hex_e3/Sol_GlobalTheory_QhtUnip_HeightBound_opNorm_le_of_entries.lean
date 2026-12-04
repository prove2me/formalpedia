-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.opNorm_le_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:56.22581+00:00
-- url     : https://prove2.me/submissions/093529be-5e01-4150-b93b-972b75903a09

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_c4.hex_6b.Thm_GlobalTheory_MatrixBall_l2_opNorm_le_hilbertSchmidt
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
open scoped Matrix.Norms.L2Operator
namespace GlobalTheory.QhtUnip.HeightBound
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] (y : Matrix m m ℂ) {c : ℝ}
    (h : ∀ i j, ‖y i j‖ ≤ c) : (opNorm y : ℝ) ≤ Real.sqrt (∑ _i : m, ∑ _j : m, c ^ 2) := by
  have e : (opNorm y : ℝ) = ‖y‖ := by rw [Matrix.l2_opNorm_def]; rfl
  rw [e]
  refine (GlobalTheory.MatrixBall.l2_opNorm_le_hilbertSchmidt y).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
end GlobalTheory.QhtUnip.HeightBound
