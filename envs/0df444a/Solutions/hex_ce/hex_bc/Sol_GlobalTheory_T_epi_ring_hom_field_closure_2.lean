-- Prove2me | solution 2 for GlobalTheory.T.epi_ring_hom_field_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:16.268933+00:00
-- url     : https://prove2.me/submissions/35c612bc-55ef-4fcf-9a1b-cab3c5ddcf5b

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosure
import Mathlib
import Definitions.hex_77.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosureStatement
import Theorems.hex_27.hex_1e.Thm_GlobalTheory_CompanionTheory_Ggeo_epi_subfield_closure_range_eq_top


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
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F), (∀ (T : Type) [CommRing T] (g₁ g₂ : F →+* T), g₁.comp β = g₂.comp β → g₁ = g₂) → Subfield.closure (Set.range β) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top | exact GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top | (intros; apply GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top <;> assumption)
end _root_.GlobalTheory.T
