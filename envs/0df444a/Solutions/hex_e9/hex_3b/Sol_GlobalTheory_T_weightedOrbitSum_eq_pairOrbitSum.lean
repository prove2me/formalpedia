-- Prove2me | solution 1 for GlobalTheory.T.weightedOrbitSum_eq_pairOrbitSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:02.13887+00:00
-- url     : https://prove2.me/submissions/55b570f1-1d1e-46ec-84fd-3ff3669775c2

import Mathlib
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedOrbitSumEqPairOrbitSum
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Definitions.hex_59.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedOrbitSumEqPairOrbitSumStatement
import Theorems.hex_ff.hex_0f.Thm_GlobalTheory_OrbitUnfold_orbitSum_eq_pairSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ Y : Type} [Group Γ] [MulAction Γ Y] (F : Y → Γ → ℂ), (∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ) → (∀ y : Y, (MulAction.stabilizer Γ y : Set Γ).Finite) → (∀ y : Y, (Function.support (F y)).Finite) → {o : MulAction.orbitRel.Quotient Γ Y | ∃ γ, F (Quotient.out o) γ ≠ 0}.Finite → ∑ᶠ o : MulAction.orbitRel.Quotient Γ Y, ((Nat.card (MulAction.stabilizer Γ (Quotient.out o)) : ℕ) : ℂ)⁻¹ * ∑ᶠ γ : Γ, F (Quotient.out o) γ = pairSum F := by
  first | exact @GlobalTheory.OrbitUnfold.orbitSum_eq_pairSum | exact GlobalTheory.OrbitUnfold.orbitSum_eq_pairSum | (intros; apply GlobalTheory.OrbitUnfold.orbitSum_eq_pairSum <;> assumption)
end _root_.GlobalTheory.T
