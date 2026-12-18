-- Prove2me | Theorems.hex_41.hex_35.Thm_GlobalTheory_Poinc_Sep_LiesCube_alternating_alg
-- name    : GlobalTheory.Poinc.Sep.LiesCube.alternating_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:40.959429+00:00
-- url     : https://prove2.me/theorems/4135e8ca-623c-5c66-9917-5634ca8c1637
-- title:
--   Lies Cube: alternating alg
-- statement:
--   The Lies Cube construction uses the alternating alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedTorsionTorusExtensionRespectCubical.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedTorsionTorusExtensionRespectCubical.lean#L27-L40

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Definitions.hex_77.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDataFramedTorsionPointTorusExtStatement
import Definitions.hex_fc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointFrameMulEqIntegralGeneratorsStatement
import Definitions.hex_fd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationSectionsExtendingPointsMultiplyStatement
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalPointsAbelianPartsMultiplyStatement
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFramesRespectCubicalStructuresStatement
import Definitions.hex_a6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationCubicalStructureGenericFibreStatement
import Definitions.hex_63.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramedTorsionTorusExtensionRespectCubical
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.Poinc.Tors
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.LiesCube

theorem GlobalTheory.Poinc.Sep.LiesCube.alternating_alg {M : Type} [CommGroup M] (u e w f t : Finset (Fin 3) → M) (a b c : M)
    (v : ∀ S, u S * e S * w S = f S * t S)
    (c₁ : f {0, 1, 2} * f {0} * f {1} * f {2} * (t {0, 1, 2} * t {0} * t {1} * t {2}) * b =
      a * (f {0, 1} * f {0, 2} * f {1, 2} * f ∅) * (t {0, 1} * t {0, 2} * t {1, 2} * t ∅))
    (c₂ : u {0, 1, 2} * u {0} * u {1} * u {2} * c = a * (u {0, 1} * u {0, 2} * u {1, 2} * u ∅)) :
    e {0, 1, 2} * e {0} * e {1} * e {2} * (w {0, 1, 2} * w {0} * w {1} * w {2}) * b =
      c * (e {0, 1} * e {0, 2} * e {1, 2} * e ∅) * (w {0, 1} * w {0, 2} * w {1, 2} * w ∅) := by sorry
