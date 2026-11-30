-- Prove2me | Theorems.hex_37.hex_29.Thm_GlobalTheory_WeierstrassCurve_OriginTangent_epsScale_ptHom
-- name    : GlobalTheory.WeierstrassCurve.OriginTangent.epsScale_ptHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:11:58.847799+00:00
-- url     : https://prove2.me/theorems/3729d944-4364-5cdd-a1f3-5b487f7f1d40
-- title:
--   Origin Tangent: eps Scale pt Hom
-- statement:
--   The Origin Tangent construction uses the eps Scale pt Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsUnimodularSolZeroNeg.lean#L107-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsUnimodularSolZeroNeg.lean#L107-L122

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsUnimodularSolZeroNeg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve
open scoped CategoryTheory.Obj UpperHalfPlane
noncomputable section
open GlobalTheory GlobalTheory.WeierstrassCurve GlobalTheory.WeierstrassCurve.OriginTangent
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {A : Type} [CommRing A]

theorem GlobalTheory.WeierstrassCurve.OriginTangent.epsScale_ptHom (f : R →+* A) (c : A)
    (h : IsUnimodularSol (W.map ((algebraMap A (DualNumber A)).comp f)) ![DualNumber.eps, -1, 0]) :
    ∃ h', spMap (epsScaleR c) ≫
        ptHom W ((algebraMap A (DualNumber A)).comp f) ![DualNumber.eps, -1, 0] h =
      ptHom W ((algebraMap A (DualNumber A)).comp f) ![TrivSqZeroExt.inr c, -1, 0] h' := by sorry
