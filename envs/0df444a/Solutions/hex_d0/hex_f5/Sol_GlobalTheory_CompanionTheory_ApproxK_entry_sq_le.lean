-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ApproxK.entry_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:02:34.593012+00:00
-- url     : https://prove2.me/submissions/683fbb70-41e6-460e-9300-75feaf4058b0

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Theorems.hex_be.hex_50.Thm_GlobalTheory_CompanionTheory_ApproxK_nsq_eq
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
theorem _root_.solution (y : Mat n) (a b : Fin n) : ‖(y - 1) a b‖ ^ 2 ≤ frob y := by
  rw [frob, nsq_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ‖(y - 1) a b‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => ‖(y - 1) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
end GlobalTheory.CompanionTheory.ApproxK
