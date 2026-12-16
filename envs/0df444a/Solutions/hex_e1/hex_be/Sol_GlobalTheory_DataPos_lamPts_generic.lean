-- Prove2me | solution 1 for GlobalTheory.DataPos.lamPts_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:41:19.170747+00:00
-- url     : https://prove2.me/submissions/71a70a50-b3d0-4e5a-a39d-c216b2920c9f

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauDiagEqUnitMulPsiSq
import Definitions.hex_b5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsJKToOpenTop
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefiningDegenerationDataTauCoordinateUnit
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataPeriodDiagonalMemMaxIdealMulGene
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_49.hex_b3.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_toUnit_TK_left
import Theorems.hex_03.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_toUnit_TK_left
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DataPos
variable {V : Type} [CommRing V] [IsDomain V]
namespace GlobalTheory.DataPos
theorem _root_.solution (D : DegPre V) (a b : D.X) (k : Fin 4) :
    lamPts (toUnit (TK V) ≫ D.c a) (toUnit (TK V) ≫ D.c b) k = jK V ≫ lamPts (D.c a) (D.c b) k := by
  have e : (toUnit (TK V)).left = jK V := GlobalTheory.Mum.UnitValuedLeadingSection.toUnit_TK_left V
  fin_cases k
  · show ((toUnit (TK V) ≫ D.c a) * (toUnit (TK V) ≫ D.c b)).left = jK V ≫ (D.c a * D.c b).left
    rw [← MonObj.comp_mul, Over.comp_left, e]
  · show (toUnit (TK V) ≫ D.c a).left = jK V ≫ (D.c a).left
    rw [Over.comp_left, e]
  · show (toUnit (TK V) ≫ D.c b).left = jK V ≫ (D.c b).left
    rw [Over.comp_left, e]
  · show (1 : TK V ⟶ D.P.A).left = jK V ≫ (1 : 𝟙_ _ ⟶ D.P.A).left
    rw [← e, ← Over.comp_left, MonObj.comp_one]
end GlobalTheory.DataPos
