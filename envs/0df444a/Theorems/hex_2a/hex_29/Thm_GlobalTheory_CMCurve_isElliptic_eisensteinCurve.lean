-- Prove2me | Theorems.hex_2a.hex_29.Thm_GlobalTheory_CMCurve_isElliptic_eisensteinCurve
-- name    : GlobalTheory.CMCurve.isElliptic_eisensteinCurve
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:44:47.139233+00:00
-- url     : https://prove2.me/theorems/2a298932-2676-5b29-b6ff-52a8c3d7f6c9
-- title:
--   CMCurve: is Elliptic eisenstein Curve
-- statement:
--   The CMCurve construction uses the is Elliptic eisenstein Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEisensteinCurve.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEisensteinCurve.lean#L74-L75

import Mathlib
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqOfIsLieComb
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw GlobalTheory.WeightScale GlobalTheory.QuadraticAction
noncomputable section
open GlobalTheory GlobalTheory.CMCurve
variable {R : Type} [CommRing R]

theorem GlobalTheory.CMCurve.isElliptic_eisensteinCurve (h3 : IsUnit (3 : R)) : (eisensteinCurve R).IsElliptic := by sorry
