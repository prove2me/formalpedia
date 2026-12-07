-- Prove2me | solution 1 for GlobalTheory.AdTh.SerOne.guard_of_splitOffBad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:23.394599+00:00
-- url     : https://prove2.me/submissions/ec0e3e08-88fe-46d0-9494-abe1b1e111d8

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GamAtOfLawsJ
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_77.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecond
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_a1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAtRecordCore
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEqFockVarsCore
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedData
import Definitions.hex_c7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoefficientMapExtremalEqPhaseSmulLettersStatement
import Definitions.hex_36.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeriesStatement
import Definitions.hex_bf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelUnitValues
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_ClassScalarCompare_conjLat_conjLat
import Theorems.hex_67.hex_40.Thm_GlobalTheory_ClassScalarCompare_guard_conjLat
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a3.hex_bc.Thm_GlobalTheory_RepsCompare_suppSplitOff_iff
import Theorems.hex_74.hex_87.Thm_GlobalTheory_RepsCompare_suppSplitOff_of_splitOffBad
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_a9.hex_40.Thm_GlobalTheory_SplitReps_exists_conjLat
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SerOne
open GlobalTheory.ClassScalarValue GlobalTheory.PtId
namespace GlobalTheory.AdTh.SerOne
theorem _root_.solution {D : D7} (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = Formalism.L2.Pj.stdLat D.host.E V.rank)
    {H : Geo.Tor.Host D.host.E} (l : Geo.Tor.Level H) {bad : ℕ} (h2 : 2 ∣ bad) (hM : l.M ∣ bad) {h : GA D V}
    (hs : SplitOffBad V bad h) : GlobalTheory.ClassScalarCompare.Guard H bad (Bridge.hLat V (fin V h)) := by
  obtain ⟨e, e1, e2, e3, e4⟩ := (GlobalTheory.RepsCompare.suppSplitOff_iff _ _ _).1
    (GlobalTheory.RepsCompare.suppSplitOff_of_splitOffBad _ _ _ hs)
  have hs' : GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * l.M) (finHom V h).1 := by
    refine ⟨e, e1, e2, fun v hv => ⟨(e3 v hv).1, fun hm => (e3 v hv).2 ?_⟩, e4⟩
    rw [Nat.cast_mul] at hm
    refine (v.isPrime.mem_or_mem hm).elim id fun h => ?_
    obtain ⟨u, rfl⟩ := hM
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨-, c1, c2, -, -, c5⟩ := GlobalTheory.SplitReps.exists_conjLat V hg hL H l bad h2 h hs'
  have g := GlobalTheory.ClassScalarCompare.guard_conjLat (H := H)
    (L := (GlobalTheory.UnRep.FullReps.conjLat H (Bridge.hLat V (fin V h))).La) ⟨c1, c2, c5⟩
  have e2 : (GlobalTheory.ClassScalarCompare.conjLat (GlobalTheory.UnRep.FullReps.conjLat H (Bridge.hLat V (fin V h))).La).La =
    Bridge.hLat V (fin V h) := GlobalTheory.ClassScalarCompare.conjLat_conjLat _
  rwa [e2] at g
end GlobalTheory.AdTh.SerOne
