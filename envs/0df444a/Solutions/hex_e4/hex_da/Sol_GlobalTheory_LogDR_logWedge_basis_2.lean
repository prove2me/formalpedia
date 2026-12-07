-- Prove2me | solution 2 for GlobalTheory.LogDR.logWedge_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:11:22.949878+00:00
-- url     : https://prove2.me/submissions/22e35764-65af-4e1d-a8a7-7cc284172589

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTop
import Theorems.hex_d4.hex_05.Thm_GlobalTheory_LogDR_logWedge_eq_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.LogDR
theorem _root_.solution : ∀ (K : Type) [Field K] (n : ℕ) (x : Fin n → Kˣ), IsCoord x →
    LinearIndependent K (logWedge x) ∧ Submodule.span K (Set.range (logWedge x)) = ⊤ := by
  intro K _ n x hx
  rw [logWedge_eq_basis x hx]
  exact ⟨(dlogBasis x hx).ExteriorAlgebra.linearIndependent, (dlogBasis x hx).ExteriorAlgebra.span_eq⟩
end GlobalTheory.LogDR
