-- Prove2me | Theorems.hex_11.hex_5f.Thm_GlobalTheory_GenLimit_gm_mul_comp
-- name    : GlobalTheory.GenLimit.gm_mul_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:17:12.285483+00:00
-- url     : https://prove2.me/theorems/115f3055-7241-4440-9426-d4000204ac73
-- title:
--   Gen Limit: gm mul comp
-- statement:
--   The Gen Limit construction uses the gm mul comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L75-L80

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

theorem GlobalTheory.GenLimit.gm_mul_comp {X X' Y Z : Scheme.{0}} (r : Z ⟶ Y) (q : Y ⟶ X) (q' : Y ⟶ X') (z : Z)
    {U V : X.Opens} {W : X'.Opens} (hU : q (r z) ∈ U) (hV : q (r z) ∈ V) (hW : q' (r z) ∈ W)
    {a : Γ(X, U)ˣ} {b : Γ(X', W)ˣ} {d : Γ(X, V)ˣ}
    (h : gm q (r z) U a = gm q' (r z) W b * gm q (r z) V d) :
    gm (r ≫ q) z U a = gm (r ≫ q') z W b * gm (r ≫ q) z V d := by sorry
