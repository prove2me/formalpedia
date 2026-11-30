-- Prove2me | Theorems.hex_2a.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_HostAutTrans_existsUnique_hostAut_comp
-- name    : GlobalTheory.CompanionTheory.Ar.HostAutTrans.existsUnique_hostAut_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:28.484276+00:00
-- url     : https://prove2.me/theorems/2a736a77-c14d-513e-85a5-c33e631a8d4c
-- title:
--   Host Aut Trans: exists Unique host Aut comp
-- statement:
--   The Host Aut Trans construction uses the exists Unique host Aut comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueHostAutEmbedding.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueHostAutEmbedding.lean#L9-L21

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Mathlib
import Definitions.hex_e1.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HostAutTrans

theorem GlobalTheory.CompanionTheory.Ar.HostAutTrans.existsUnique_hostAut_comp : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [IsGalois ℚ E] (τ τ' : E →+* ℂ), τ (H.rt : E) = H.rt0 → τ' (H.rt : E) = H.rt0 → ∃! g : HostAut H, τ' = τ.comp g.σ.toRingHom := by sorry
