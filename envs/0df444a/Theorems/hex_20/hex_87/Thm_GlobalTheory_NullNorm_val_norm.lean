-- Prove2me | Theorems.hex_20.hex_87.Thm_GlobalTheory_NullNorm_val_norm
-- name    : GlobalTheory.NullNorm.val_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:55.171143+00:00
-- url     : https://prove2.me/theorems/2087bfb1-cdd7-5e0e-a7e5-ffd246b91cd1
-- title:
--   Null Norm: val norm
-- statement:
--   The Null Norm construction uses the val norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormNullValEqNormTheta.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormNullValEqNormTheta.lean#L71-L76

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Definitions.hex_07.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.NullNorm

theorem GlobalTheory.NullNorm.val_norm {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {rig : LB.Gen (L.pull (eSec A))} {N : ℕ}
    {α} (h : Out.IsNormMul A L rig N α) {Z : Scheme.{0}} (r : Z ⟶ S) (z : Z) {J} (hJ : Good L z J) :
    val α (r ≫ eSec A) z J = val rig r z J ^ ((N : ℤ) ^ 2) * (val rig r z J)⁻¹ := by sorry
