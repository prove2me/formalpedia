-- Prove2me | Theorems.hex_1e.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_mul_homog
-- name    : GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_mul_homog
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:46:24.290098+00:00
-- url     : https://prove2.me/theorems/1e072525-f999-5190-bf53-e5e1eb71f9db
-- title:
--   Form Families: aeval mul homog
-- statement:
--   The Form Families construction uses the aeval mul homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L13-L26

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_mul_homog {σ R : Type*} [CommRing R] [Algebra ℤ R] {P : MvPolynomial σ ℤ} {n : ℕ}
    (hP : P.IsHomogeneous n) (a : R) (x : σ → R) :
    aeval (fun j => a * x j) P = a ^ n * aeval x P := by sorry
