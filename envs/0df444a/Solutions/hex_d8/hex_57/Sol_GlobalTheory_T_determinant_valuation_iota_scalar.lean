-- Prove2me | solution 1 for GlobalTheory.T.determinant_valuation_iota_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:06.890243+00:00
-- url     : https://prove2.me/submissions/2183c1c8-a9f4-4ff8-aa2e-bd24d4cb0b6f

import Mathlib
import Definitions.hex_78.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationIotaScalar
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_12.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationIotaScalarStatement
import Theorems.hex_2f.hex_15.Thm_GlobalTheory_DetInv_lead_det_all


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (N h : ℕ) , h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (ψ : RL p O Λ →+* RL p O Λ) (Φ : FreeForm D N ψ) (σ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta σ f → D.lieRank σ ≤ N ∧ ∃ c : C, c ≠ 0 ∧ Lead ((algebraMap O C).comp f) (inA (xi ε)) Φ.F.det (D.lieRank σ) c := by
  first | exact @GlobalTheory.DetInv.lead_det_all | exact GlobalTheory.DetInv.lead_det_all | (intros; apply GlobalTheory.DetInv.lead_det_all <;> assumption)
end _root_.GlobalTheory.T
