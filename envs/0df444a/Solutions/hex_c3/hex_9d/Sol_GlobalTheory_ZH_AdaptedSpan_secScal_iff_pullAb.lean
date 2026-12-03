-- Prove2me | solution 1 for GlobalTheory.ZH.AdaptedSpan.secScal_iff_pullAb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:03:25.227216+00:00
-- url     : https://prove2.me/submissions/6757fd7d-48f4-4ebe-97f0-9645f7f3abd8

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecScalIffPullAb
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AdaptedSpan
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation GlobalTheory.IntegralCombination
variable {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ZH.AdaptedSpan
theorem _root_.solution (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F] {k : ℕ} {α : D.X}
    (s : SecAbF D F k α) (g : SecAb D k α) (r : V) :
    GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) s (D.famφB α) (DegPre.famε k) g (DegPre.prB D F).left
      (scal (DegPre.BF D F).hom r) ↔ pullAb D F k α g = toF V F r • s :=
  secScal_iff (prB_over D F) (GC.famφ_eq D F α) D.P.isLB s g _ (toF V F)
    ((Over.w (DegPre.prB D F)).symm.trans (prB_over D F)) r
end GlobalTheory.ZH.AdaptedSpan
