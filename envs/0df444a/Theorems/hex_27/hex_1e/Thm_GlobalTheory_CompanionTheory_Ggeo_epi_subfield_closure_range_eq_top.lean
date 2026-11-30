-- Prove2me | Theorems.hex_27.hex_1e.Thm_GlobalTheory_CompanionTheory_Ggeo_epi_subfield_closure_range_eq_top
-- name    : GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:15.408121+00:00
-- url     : https://prove2.me/theorems/271ea281-e4cd-4135-8943-882a5c60f702
-- title:
--   Ggeo: epi subfield closure range eq top
-- statement:
--   The Ggeo construction uses the epi subfield closure range eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpiRingHomFieldClosure.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpiRingHomFieldClosure.lean#L7-L10

import Mathlib
import Definitions.hex_c0.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SubfieldClosureEqTopOfEpi
import Definitions.hex_d3.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F),
    (∀ (T : Type) [CommRing T] (g₁ g₂ : F →+* T), g₁.comp β = g₂.comp β → g₁ = g₂) →
    Subfield.closure (Set.range β) = ⊤ := by sorry
