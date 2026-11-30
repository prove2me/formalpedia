-- Prove2me | Theorems.hex_43.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_isDVR_intAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocModel.isDVR_intAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:26.152443+00:00
-- url     : https://prove2.me/theorems/4322cf06-6fdf-5a0b-985d-ee3a3bd75296
-- title:
--   Loc Model: is DVR int At
-- statement:
--   The Loc Model construction uses the is DVR int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L199-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L199-L200

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {F' : Type} [Field F'] [NumberField F'] (v : HeightOneSpectrum (𝓞 F'))

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocModel.isDVR_intAt : IsDiscreteValuationRing (intAt v) := by sorry
