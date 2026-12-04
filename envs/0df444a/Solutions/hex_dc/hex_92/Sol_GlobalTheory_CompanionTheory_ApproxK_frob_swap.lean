-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ApproxK.frob_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:45:34.472811+00:00
-- url     : https://prove2.me/submissions/b94ff923-0ba6-4b22-bf24-598e2403c341

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Theorems.hex_88.hex_0c.Thm_GlobalTheory_CompanionTheory_ApproxK_nsq_mul_left
import Theorems.hex_85.hex_6a.Thm_GlobalTheory_CompanionTheory_ApproxK_nsq_mul_right
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob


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
theorem _root_.solution (k : UK n) (z : Mat n) : frob (k.1 * z) = frob (z * k.1) := by
  have h1 : k.1 * (k.1)ᴴ = 1 := Unitary.mul_star_self_of_mem k.2
  have h2 : (k.1)ᴴ * k.1 = 1 := Unitary.star_mul_self_of_mem k.2
  have e1 : k.1 * z - 1 = k.1 * (z - (k.1)ᴴ) := by rw [Matrix.mul_sub, h1]
  have e2 : z * k.1 - 1 = (z - (k.1)ᴴ) * k.1 := by rw [Matrix.sub_mul, h2]
  unfold frob
  rw [e1, e2, nsq_mul_left, nsq_mul_right]
end GlobalTheory.CompanionTheory.ApproxK
