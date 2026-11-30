-- Prove2me | solution 1 for GlobalTheory.FrameTwistCompare.bilLog_eq_bil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:36:18.587577+00:00
-- url     : https://prove2.me/submissions/85c88994-1ab5-42c3-96bd-e5fb9f3794fb

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ScaledBilinearLog
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_53.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_IntegralFamilyPointZero
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameTwistCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf CZ)
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledBilinearLog
attribute [local instance] Over.cartesianMonoidalCategory
open MvPowerSeries
variable {S : Type} [CommRing S]
variable {n d : ℕ}
variable {c : Fin d → Fin d → S} {P Q : Pt S n d}
variable [Algebra ℚ S]
namespace GlobalTheory.FrameTwistCompare
theorem _root_.solution (ℓ : Pt S 1 d) (c : Fin d → Fin d → S) (P Q : Pt S n d) :
    bilLog ℓ (Matrix.of c) P Q = bil c (comp1 ℓ P) (comp1 ℓ Q) := by
  simp only [bilLog, bil, Matrix.of_apply, smul_eq_C_mul, _root_.mul_assoc]
end GlobalTheory.FrameTwistCompare
