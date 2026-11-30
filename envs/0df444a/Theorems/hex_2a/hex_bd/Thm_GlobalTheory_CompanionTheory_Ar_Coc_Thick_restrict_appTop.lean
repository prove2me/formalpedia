-- Prove2me | Theorems.hex_2a.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_restrict_appTop
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.restrict_appTop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:06.756653+00:00
-- url     : https://prove2.me/theorems/2abddb12-1fe5-5e44-8f03-ef965583d2cb
-- title:
--   Thick: restrict app Top
-- statement:
--   The Thick construction uses the restrict app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L224-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L224-L235

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.restrict_appTop {Y Z : Scheme.{0}} (f : Y ⟶ Z) (U : Z.Opens) (a : Γ(U.toScheme, ⊤)) :
    (f ⁻¹ᵁ U).topIso.hom.hom ((f ∣_ U).appTop.hom a) = (f.app U).hom (U.topIso.hom.hom a) := by sorry
