-- Prove2me | solution 2 for GlobalTheory.RowsNonzero.exists_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:18.521169+00:00
-- url     : https://prove2.me/submissions/7be7a6a3-4802-4bc0-9527-08b7ad8544fc

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHeckeOpFullOfLevel
import Theorems.hex_e1.hex_28.Thm_GlobalTheory_RowsNonzero_isHeckeOpFull_of_level
import Theorems.hex_cf.hex_2b.Thm_GlobalTheory_RowsNonzero_exists_part_ne_bot
import Theorems.hex_c1.hex_bd.Thm_GlobalTheory_RowsNonzero_mult_le_principal
import Theorems.hex_c3.hex_47.Thm_GlobalTheory_RowsNonzero_atTypePrimes_rows
import Theorems.hex_e2.hex_82.Thm_GlobalTheory_RowsNonzero_atTypePrimes_lift
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_79.hex_50.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterMatchingGaps_mem_finS
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DownUpLambdaOperators_mem_typePlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.RowsNonzero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.RowsNonzero
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hE : R.models_HE) (hM : GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.MatchAll R F) (b : Bool) (i : Fin D.R.m)
    (hW : 0 < GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification.dGood R F b i) :
    ∃ (c : GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.Eig D) (x : R.HE.H), x ≠ 0 ∧ R.HE.e x ∈ R.EEat (R.levR F b) ∧ x ∈ GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.partE R c := by
  obtain ⟨c, hc⟩ := exists_part_ne_bot (θ := R.θ) (M := R.MW i (sg0 D A)) (atTypePrimes_lift R hL i R.triv)
    (atTypePrimes_lift R hL i (R.levL F b (sg0 D A))) R.eG (RealDat.eC (A := A) (sg0 D A)) hW
  obtain ⟨h1, h2, h3⟩ := hM.2 b i c
  have h4 : GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.EEc R (R.levR F b) c ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h3
    exact hc ((Submodule.finrank_eq_zero (S := GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.Wc' R i (R.levL F b (sg0 D A)) c)).1 h3.symm)
  obtain ⟨U, hU, hU0⟩ := (Submodule.ne_bot_iff _).1 h4
  have hm : U ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) :=
    mult_le_principal (R.dat0 R.triv) (R.levR F b) hU.2.1
  have ht : U ∈ R.EEat R.triv := ⟨hm, hU.2.2⟩
  obtain ⟨x, rfl⟩ : U ∈ LinearMap.range R.HE.e := hE.2.1 ▸ ht
  have hS : GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.typePlaces D = GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D :=
    Finset.ext fun v => (GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.mem_typePlaces D v).trans (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.mem_finS D v).symm
  refine ⟨c, x, fun h0 => hU0 (by rw [h0, map_zero]), hU.2, ⟨?_, ht⟩⟩
  rw [hS]
  exact (mem_partFull ..).2 ⟨hm, fun P d B hB =>
    ((mem_partFull ..).1 hU.1).2 P d B (isHeckeOpFull_of_level (atTypePrimes_rows R hL _) hB)⟩
end GlobalTheory.RowsNonzero
