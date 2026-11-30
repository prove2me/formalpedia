-- Prove2me | solution 1 for GlobalTheory.T.relative_lattice_element_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:34.827055+00:00
-- url     : https://prove2.me/submissions/3377f250-ea3f-4052-81aa-2591237ee914

import Mathlib
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementProperty
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Theorems.hex_1a.hex_69.Thm_GlobalTheory_DetInv_dvd_xi_of_theta_tensor_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ r : RL p O Λ, (∀ (σ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta σ f → f r = 0) → (inA (xi ε) : RL p O Λ) ∣ r := by
  first | exact @GlobalTheory.DetInv.dvd_xi_of_theta_tensor_vanish | exact GlobalTheory.DetInv.dvd_xi_of_theta_tensor_vanish | (intros; apply GlobalTheory.DetInv.dvd_xi_of_theta_tensor_vanish <;> assumption)
end _root_.GlobalTheory.T
