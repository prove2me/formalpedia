-- Prove2me | solution 1 for GlobalTheory.AdForm.LevLaw.latFr_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:11.481608+00:00
-- url     : https://prove2.me/submissions/83b88399-33db-49d5-8c9e-4ac5189ec208

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_16.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilActionEqSmulOfKeepsLatticeStatement
import Definitions.hex_3d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsKeepStandardLatticeStatement
import Definitions.hex_87.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawUnderTwoChartLevelsStatement
import Definitions.hex_2c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjectiveStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairsStatement
import Definitions.hex_ce.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionMovesByTranslatePair
import Definitions.hex_dc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulMemStdHom
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalCongruenceFixesDefiniteStepVector
import Definitions.hex_d4.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepAverageKillsThetaOfDenseFamily
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_22.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelPairActionFiniteDatumLaw
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_74.hex_6c.Thm_GlobalTheory_AdForm_coe_colStdLat
import Theorems.hex_13.hex_49.Thm_GlobalTheory_LatPairMove_latFr_rfl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevLaw
namespace GlobalTheory.AdForm.LevLaw
theorem _root_.solution (D : D7) (S : HSp D) (a : ℕ) (hS : S.rank = a) :
    latFr S hS (Formalism.L2.Col.stdLat D.host.E a) = intVec D S.rank := by
  subst hS
  rw [GlobalTheory.LatPairMove.latFr_rfl, coe_colStdLat]
end GlobalTheory.AdForm.LevLaw
