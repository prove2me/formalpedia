-- Prove2me | Theorems.hex_3e.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Coc_JetPts_inL_mk
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.JetPts.inL_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:14:47.635037+00:00
-- url     : https://prove2.me/theorems/3e2cefac-ae7b-515a-b25c-1c7629f618bf
-- title:
--   Jet Pts: in L mk
-- statement:
--   The Jet Pts construction uses the in L mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermJetPointComposition.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermJetPointComposition.lean#L76-L79

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_b1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointComposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.JetPts
variable {k : Type} [Field k] {d : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Coc.JetPts.inL_mk (B : Type) [CommRing B] [Algebra k B] (p : ℕ) :
    inL (k := k) B p (Ideal.Quotient.mk _ (MvPolynomial.X ())) = dQ B p := by sorry
