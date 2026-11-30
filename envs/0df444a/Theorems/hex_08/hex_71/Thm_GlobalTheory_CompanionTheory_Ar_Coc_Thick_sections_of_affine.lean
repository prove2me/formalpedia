-- Prove2me | Theorems.hex_08.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_sections_of_affine
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.sections_of_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:06.580981+00:00
-- url     : https://prove2.me/theorems/0871bee9-6a2c-5915-bb4d-067b07012d33
-- title:
--   Thick: sections of affine
-- statement:
--   The Thick construction uses the sections of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L38-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L38-L98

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

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.sections_of_affine (e : ∀ U : Z.Opens, Fin n → Γ(Y, π ⁻¹ᵁ U))
    (he : ∀ (U V : Z.Opens) (h : U ≤ V) (i : Fin n),
      (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom (e V i) = e U i)
    (haff : ∀ U : Z.Opens, IsAffineOpen U → ∀ f : Γ(Y, π ⁻¹ᵁ U),
      ∃! c : Fin n → Γ(Z, U), f = ∑ i, (π.app U).hom (c i) * e U i)
    (W : Z.Opens) (f : Γ(Y, π ⁻¹ᵁ W)) :
    ∃! c : Fin n → Γ(Z, W), f = ∑ i, (π.app W).hom (c i) * e W i := by sorry
