-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.isAlgebraic_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:29.572866+00:00
-- url     : https://prove2.me/submissions/0ac5e04c-ee07-4809-87af-29fb867bd8d0

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {C : Type*} [Field C] (ψ : C[X]) (hψ : ψ ≠ 0)
    (hc : ∀ i, IsAlgebraic ℤ (ψ.coeff i)) {ρ : C} (hρ : ψ.eval ρ = 0) : IsAlgebraic ℤ ρ := by
  have hl : ψ ∈ lifts (algebraMap (Subalgebra.algebraicClosure ℤ C) C) :=
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨ψ.coeff i, hc i⟩, rfl⟩
  obtain ⟨q, rfl⟩ := mem_lifts _ |>.1 hl
  have h : IsAlgebraic (Subalgebra.algebraicClosure ℤ C) ρ := by
    refine ⟨q, fun h0 => hψ (by rw [h0, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, ← eval_map]
    exact hρ
  exact h.restrictScalars ℤ
end GlobalTheory.CompanionTheory.TraceSpec
