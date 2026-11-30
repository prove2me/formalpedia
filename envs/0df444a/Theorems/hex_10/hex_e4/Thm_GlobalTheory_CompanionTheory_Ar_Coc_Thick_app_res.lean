-- Prove2me | Theorems.hex_10.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_app_res
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.app_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:11.89376+00:00
-- url     : https://prove2.me/theorems/10e46664-c51e-5974-b7a4-8557cd39eb7d
-- title:
--   Thick: app res
-- statement:
--   The Thick construction uses the app res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L16-L19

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
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.app_res {U V : Z.Opens} (h : U ≤ V) (a : Γ(Z, V)) :
    (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom ((π.app V).hom a) =
      (π.app U).hom ((Z.presheaf.map (homOfLE h).op).hom a) := by sorry
