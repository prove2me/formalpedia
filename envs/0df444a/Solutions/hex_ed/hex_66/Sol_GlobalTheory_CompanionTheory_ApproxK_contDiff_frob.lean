-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ApproxK.contDiff_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:57:21.41123+00:00
-- url     : https://prove2.me/submissions/601f559d-073a-499c-b96f-bb296c710fa7

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Theorems.hex_be.hex_50.Thm_GlobalTheory_CompanionTheory_ApproxK_nsq_eq
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ApproxK
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveK
open GlobalTheory.CompanionTheory.KerUniq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace msK
variable {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_21
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_22
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_23
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_25
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_27
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_29
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_32
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_33
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_35
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_36
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_37
namespace GlobalTheory.CompanionTheory.ApproxK
theorem _root_.solution : ContDiff ℝ ∞ (frob : Mat n → ℝ) := by
  have : (frob : Mat n → ℝ) = fun y => ∑ a, ∑ b, ‖(y - 1) a b‖ ^ 2 := by
    funext y; exact nsq_eq _
  rw [this]
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
  have h : ContDiff ℝ ∞ fun y : Mat n => (y - 1) a b :=
    contDiff_pi.1 (contDiff_pi.1 (contDiff_id.sub contDiff_const) a) b
  exact (contDiff_norm_sq ℝ).comp h
end GlobalTheory.CompanionTheory.ApproxK
