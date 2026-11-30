-- Prove2me | solution 1 for CompanionTheory.PlaceDict.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:57.529423+00:00
-- url     : https://prove2.me/submissions/dca09725-7061-4be9-8aee-2d0e62b40a40

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
import Theorems.hex_cb.hex_91.Thm_CompanionTheory_PlaceDict_val_eq_one
import Theorems.hex_d9.hex_e3.Thm_CompanionTheory_PlaceDict_frac
import Theorems.hex_ff.hex_53.Thm_CompanionTheory_PlaceDict_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace CompanionTheory.PlaceDict
theorem _root_.solution [Algebra.IsAlgebraic E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω)
    (hg : ∀ b : 𝓞 Ω, g • b ∈ cen A → b ∈ cen A) {x : Ω} (hx : x ∈ A) : g x ∈ A := by
  obtain ⟨b, s, hs, e⟩ := frac E A hx
  have h1 := val_eq_one fun h => hs (hg s h)
  have h2 := int_le A (g • b)
  rw [coe_smul, ← e, map_mul, map_mul, ← coe_smul g s, h1, mul_one] at h2
  exact (A.valuation_le_one_iff _).1 h2
end CompanionTheory.PlaceDict
