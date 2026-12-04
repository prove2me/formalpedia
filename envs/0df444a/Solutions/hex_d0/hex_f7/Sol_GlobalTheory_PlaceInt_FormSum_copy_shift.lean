-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FormSum.copy_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:30.242488+00:00
-- url     : https://prove2.me/submissions/b720e2b3-c3f8-4105-8a12-09f531969126

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Definitions.hex_87.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentialsStatement
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGaugeStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatioStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConnectionValueLevelKappaMulPullbackStatement
import Definitions.hex_38.hex_25.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleEq
import Definitions.hex_d1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProductStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_a0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModelStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPointStatement
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitude
import Theorems.hex_e8.hex_7a.Thm_GlobalTheory_PlaceInt_FormSum_sm_one
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_addV
import Theorems.hex_55.hex_58.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_comp
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_cpt
import Theorems.hex_bc.hex_be.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_pt
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_shift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
namespace GlobalTheory.PlaceInt.FormSum
theorem _root_.solution {α : Fin n → Fin d → V} (hα : ∀ b, Small (α b)) (b : Fin n) (f : PS V 1 d) :
    evV (n := n) ![pt V d b] (shift B.G.F (fun _ => α b) f) = shift B.G.F α (evV (n := n) ![pt V d b] f) := by
  have h1 : Sm (![pt V d b] : Fin 1 → Pt V n d) := sm_one (sm_pt b)
  have h2 : Sm (fun c : Fin 1 => addV B.G.F (pt V d c) (cpt ((fun _ => α b) c)) : Fin 1 → Pt V 1 d) :=
    sm_shift B (fun _ => hα b)
  have h3 : Sm (fun c => addV B.G.F (pt V d c) (cpt (α c)) : Fin n → Pt V n d) := sm_shift B hα
  unfold GlobalTheory.PlaceInt.shift
  rw [evV_comp h2 h1, evV_comp h1 h3]
  congr 1
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have eL := evV_addV B.G.F h1 (sm_pt (V := V) (d := d) (n := 1) 0) (sm_cpt (n := 1) (hα b))
  rw [evV_pt h1, evV_cpt h1] at eL
  refine eL.trans ?_
  exact (evV_pt h3 b).symm
end GlobalTheory.PlaceInt.FormSum
