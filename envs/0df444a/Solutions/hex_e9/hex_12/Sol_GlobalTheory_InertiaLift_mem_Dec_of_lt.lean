-- Prove2me | solution 1 for GlobalTheory.InertiaLift.mem_Dec_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T17:47:52.209912+00:00
-- url     : https://prove2.me/submissions/2f7c7258-f271-4980-a773-09be340f2b86

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Pointwise
open GlobalTheory GlobalTheory.InertiaLift
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
omit [IsAlgClosure F Ω]
namespace GlobalTheory.InertiaLift
theorem _root_.solution {A : ValuationSubring Ω} {σ : G F Ω}
    (h : ∀ y, A.valuation (σ y) < 1 ↔ A.valuation y < 1) : σ ∈ Dec (F := F) A := by
  have key : ∀ y, y ∈ A ↔ (y = 0 ∨ ¬ A.valuation y⁻¹ < 1) := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have h0 : 0 < A.valuation y := zero_lt_iff.mpr (by simpa using hy)
      rw [← A.valuation_le_one_iff, map_inv₀, inv_lt_one₀ h0, not_lt]
      simp [hy]
  show σ • A = A
  ext y
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, key, key y,
    ← h, map_inv₀ σ, mul_inv_apply, map_eq_zero_iff _ (σ⁻¹ : G F Ω).injective]
end GlobalTheory.InertiaLift
