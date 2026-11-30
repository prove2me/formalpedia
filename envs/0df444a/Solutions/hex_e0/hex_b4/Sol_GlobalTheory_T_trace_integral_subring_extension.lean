-- Prove2me | solution 1 for GlobalTheory.T.trace_integral_subring_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:00.549258+00:00
-- url     : https://prove2.me/submissions/d183b7e4-9e1d-4873-a254-9b4c122a9356

import Mathlib
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Mathlib
import Definitions.hex_b3.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtensionStatement
import Theorems.hex_cb.hex_dc.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_specialisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [CharZero K] (φ : K →+* L) (B₀ : Finset L) (x : L), (letI := φ.toAlgebra; FiniteDimensional K L) → ∃ B' : Finset K, ∀ A' : Subring K, (↑B' : Set K) ⊆ A' → ∃ (A : Subring L) (hA : ∀ a : A', φ a ∈ A) (_ : (↑B₀ : Set L) ⊆ A) (hx : x ∈ A) (ht : (letI := φ.toAlgebra; Algebra.trace K L x) ∈ A'), ∀ (C : Type) [Field C] [IsAlgClosed C] (ev : A' →+* C), (∀ a, IsAlgebraic ℤ (ev a)) → ∃ (n : ℕ) (ev' : Fin n → (A →+* C)), (∀ j (a : A'), ev' j ⟨φ a, hA a⟩ = ev a) ∧ (∀ j a, IsAlgebraic ℤ (ev' j a)) ∧ ev ⟨_, ht⟩ = ∑ j, ev' j ⟨x, hx⟩ := by
  first | exact @GlobalTheory.CompanionTheory.TraceSpec.trace_specialisation | exact GlobalTheory.CompanionTheory.TraceSpec.trace_specialisation | (intros; apply GlobalTheory.CompanionTheory.TraceSpec.trace_specialisation <;> assumption)
end _root_.GlobalTheory.T
