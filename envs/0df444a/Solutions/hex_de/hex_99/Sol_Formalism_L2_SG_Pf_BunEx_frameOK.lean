-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.frameOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:39:56.951964+00:00
-- url     : https://prove2.me/submissions/f4b3f729-d306-475b-98e5-d40716e01c72

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_07.hex_75.Thm_Formalism_L2_SG_Pf_BunEx_gD_ne
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sig
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
variable {D : D7}
namespace Formalism.L2.SG.Pf.BunEx
theorem _root_.solution (A : UnitaryGroupInstance D) {L : UnitaryLatticeData D} (P : AdditiveCharacterData A) (Rf : ReferenceFrame A L) :
    BunA.FrameOK A.I (gD D) Rf.e0 Rf.f0 Rf.z0 Rf.bw Rf.bwd P.psiEf where
  hg := gD_ne D
  hadd := P.psiEf_add
  hint := P.psiEf_int
  he0 := fun a => (Rf.vectorsInLattice.1 a).1
  hf0 := fun a => (Rf.vectorsInLattice.1 a).2
  hz0 := Rf.vectorsInLattice.2.1
  hbw := fun i => (Rf.vectorsInLattice.2.2 i).1
  hbwd := fun i => (Rf.vectorsInLattice.2.2 i).2
  hfe := fun a b hab => by
    have h := (Rf.gramIntegral b a).2.2
    rw [if_neg (Ne.symm hab), sub_zero] at h
    rw [unitaryCongruence.hA_symm A.I (Rf.e0 b)]; exact unitaryCongruence.Z_sig _ _ h
  hfz := fun a => (Rf.formsAtZero.2 a).2
  hbe := fun i a => by
    rw [unitaryCongruence.hA_symm A.I (Rf.e0 a)]; exact unitaryCongruence.Z_sig _ _ ((Rf.weightVectorsIntegral i).2.2 a).2.2.1
  hbb := fun i j hij => by
    have h := Rf.bw_dual i j
    rwa [if_neg hij, sub_zero] at h
end Formalism.L2.SG.Pf.BunEx
