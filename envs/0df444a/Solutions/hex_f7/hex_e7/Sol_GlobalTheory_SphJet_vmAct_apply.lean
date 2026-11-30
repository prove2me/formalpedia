-- Prove2me | solution 1 for GlobalTheory.SphJet.vmAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:43.294242+00:00
-- url     : https://prove2.me/submissions/dbd17e8c-f1a6-4309-976e-72ffaf4f393c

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
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.SphJet
theorem _root_.solution (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (k : Matrix (Fin n) (Fin n) ℂ)
    (G : PiLp 2 (fun _ : Fin n × Fin n => W)) (q : Fin n × Fin n) :
    vmAct τ k G q = ∑ p : Fin n × Fin n, (k p.1 q.1 * star (k p.2 q.2)) • τ kᴴ (G p) := rfl
end GlobalTheory.SphJet
