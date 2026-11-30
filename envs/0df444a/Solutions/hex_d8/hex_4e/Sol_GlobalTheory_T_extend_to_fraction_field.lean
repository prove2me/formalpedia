-- Prove2me | solution 1 for GlobalTheory.T.extend_to_fraction_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:41:23.369452+00:00
-- url     : https://prove2.me/submissions/ef706652-9f6d-4db4-b0ec-908f7b1a6544

import Mathlib
import Definitions.hex_c0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtendToFractionField
import Mathlib
import Definitions.hex_82.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtendToFractionFieldStatement
import Theorems.hex_32.hex_a2.Thm_GlobalTheory_CompanionTheory_Ggeo_extend_to_fraction_field_relay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O F L : Type) [CommRing O] [Field F] [CommRing L] (β : O →+* F) (θ : O →+* L), Subfield.closure (Set.range β) = ⊤ → (∀ b, β b ≠ 0 → IsUnit (θ b)) → (∀ a, β a = 0 → θ a = 0) → ∃ χ : F →+* L, χ.comp β = θ := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay | exact GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay | (intros; apply GlobalTheory.CompanionTheory.Ggeo.extend_to_fraction_field_relay <;> assumption)
end _root_.GlobalTheory.T
