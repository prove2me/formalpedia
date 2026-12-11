-- Prove2me | Theorems.hex_20.hex_97.Thm_GlobalTheory_Poinc_Sep_Frames_exists_ratio_gen
-- name    : GlobalTheory.Poinc.Sep.Frames.exists_ratio_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:01:25.164159+00:00
-- url     : https://prove2.me/theorems/20974051-f882-5446-ab90-1e971ca7d98c
-- title:
--   Frames: exists ratio gen
-- statement:
--   The Frames construction uses the exists ratio gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean#L74-L87

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_CoordCompare_exists_ratio_gen
import Theorems.hex_98.hex_3a.Thm_GlobalTheory_TorsionTranslate_exists_ratio_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.Poinc.Sep.Frames.exists_ratio_gen {K : Type} [Fintype K] {φ : K → ((𝟙_ (Over (Spec (CommRingCat.of V)))).left ⟶ D.P.A.left)}
    {ε : K → ℤ} {φF : K → ((TF (R := V) (FractionRing V)).left ⟶ D.P.A.left)}
    (hφ : ∀ k, φF k = (toUnit (TF (R := V) (FractionRing V))).left ≫ φ k)
    (G : LB.Gen (LB.LinComb D.P.L φF ε)) (hG : G.IsGen) (t : LB.Gen (LB.LinComb D.P.L φ ε)) (ht : t.IsGen) :
    ∃ x : FractionRing V, ∀ z J, Good D.P.L z J → (val G (𝟙 _) z J).val =
      cst (FractionRing V) z x * (val t (toUnit (TF (R := V) (FractionRing V))).left z J).val := by sorry
