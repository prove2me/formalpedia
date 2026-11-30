-- Prove2me | Theorems.hex_0c.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_spec_case
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.spec_case
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:19:43.562587+00:00
-- url     : https://prove2.me/theorems/0cd3dbd4-9048-4011-ba65-8b81c428e718
-- title:
--   Thick: spec case
-- statement:
--   The Thick construction uses the spec case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L135-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L135-L173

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
variable {k A J : Type} [CommRing k] [CommRing A] [CommRing J] [Algebra k A] [Algebra k J]
  {I : Type} [Fintype I] (b : Module.Basis I k J)
open TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.spec_case {Y : Scheme.{0}} (p : Y ⟶ Sp A) (q : Y ⟶ Sp J)
    (sq : IsPullback p q (spMap (algebraMap k A)) (spMap (algebraMap k J))) (f : Γ(Y, ⊤)) :
    ∃! c : I → A, f = ∑ i, p.appTop.hom (toΓ A (c i)) * q.appTop.hom (toΓ J (b i)) := by sorry
