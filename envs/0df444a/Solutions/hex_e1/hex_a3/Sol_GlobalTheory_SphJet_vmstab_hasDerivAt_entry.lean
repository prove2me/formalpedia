-- Prove2me | solution 1 for GlobalTheory.SphJet.vmstab_hasDerivAt_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:40.628844+00:00
-- url     : https://prove2.me/submissions/5ec2b862-9ac3-4c60-a1d1-579e2ad9fca5

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
namespace GlobalTheory.SphJet
theorem _root_.solution (Y : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • Y) a b) (Y a b) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • Y)) (NormedSpace.exp ((0 : ℂ) • Y) * Y) 0 :=
    hasDerivAt_exp_smul_const Y 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)
  have h2 : HasDerivAt (fun z : ℂ => L (NormedSpace.exp (z • Y))) (L Y) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact L.hasFDerivAt.comp_hasDerivAt 0 h1
  exact h2.comp_ofReal
end GlobalTheory.SphJet
