-- Prove2me | Theorems.hex_12.hex_11.Thm_GlobalTheory_FrobTwistCurve_isProjOver_comp_spMap
-- name    : GlobalTheory.FrobTwistCurve.isProjOver_comp_spMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:48.073747+00:00
-- url     : https://prove2.me/theorems/1211e695-f049-5891-9579-db9c9ad65c2e
-- title:
--   Frob Twist Curve: is Proj Over comp sp Map
-- statement:
--   The Frob Twist Curve construction uses the is Proj Over comp sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistSmoothCurve.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistSmoothCurve.lean#L11-L16

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_54.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurve
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrobTwistCurve

theorem GlobalTheory.FrobTwistCurve.isProjOver_comp_spMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') [IsIso (spMap φ)]
    {X : Scheme.{0}} {f : X ⟶ Sp R'} (h : IsProjOver f) : IsProjOver (f ≫ spMap φ) := by sorry
