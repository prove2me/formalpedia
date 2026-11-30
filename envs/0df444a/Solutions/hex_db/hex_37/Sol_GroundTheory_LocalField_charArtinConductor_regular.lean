-- Prove2me | solution 1 for GroundTheory.LocalField.charArtinConductor_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:10.822128+00:00
-- url     : https://prove2.me/submissions/a07468a6-fb6f-4e36-9de1-64e72fc2f24f

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_53.hex_32.Thm_GroundTheory_LocalField_artinCharacter_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
open Classical
namespace GroundTheory.LocalField
theorem _root_.solution :
    charArtinConductor K L (fun σ ↦ if σ = 1 then (Nat.card (L ≃ₐ[K] L) : ℂ) else 0) =
      ((residueDegree K L * differentExponent K L : ℕ) : ℂ) := by
  have hG : (Nat.card (L ≃ₐ[K] L) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [charArtinConductor]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), artinCharacter_one, ← mul_assoc,
    inv_mul_cancel₀ hG, one_mul]
  push_cast
  ring
end GroundTheory.LocalField
