-- Prove2me | Theorems.hex_0d.hex_80.Thm_P2M_GlobalTheory_CMCurve_gaussianCurve___e2f9508b31f5
-- name    : P2M_GlobalTheory_CMCurve_gaussianCurve___e2f9508b31f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:49.296374+00:00
-- url     : https://prove2.me/theorems/0d80071a-7475-5f84-a35e-602dc2633fa6
-- title:
--   P2 M Global Theory CMCurve gaussian Curve   e2f9508b31f5: P2 M Global Theory CMCurve gaussian Curve   e2f9508b31f5
-- statement:
--   The P2 M Global Theory CMCurve gaussian Curve   e2f9508b31f5 construction uses the P2 M Global Theory CMCurve gaussian Curve   e2f9508b31f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEisensteinCurve.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEisensteinCurve.lean#L20-L23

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

theorem P2M_GlobalTheory_CMCurve_gaussianCurve___e2f9508b31f5 : (gaussianCurve R).Δ = 2 ^ 6 := by sorry

alias «GlobalTheory».«CMCurve».«gaussianCurve_Δ» := P2M_GlobalTheory_CMCurve_gaussianCurve___e2f9508b31f5
