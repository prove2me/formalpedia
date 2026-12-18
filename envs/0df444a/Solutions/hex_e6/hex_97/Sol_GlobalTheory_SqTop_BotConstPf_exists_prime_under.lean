-- Prove2me | solution 1 for GlobalTheory.SqTop.BotConstPf.exists_prime_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:50:53.316858+00:00
-- url     : https://prove2.me/submissions/ffc6059e-787e-4538-8ad4-72742fe1c799

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_58.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantAtStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantNormalizedStatement
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationProportionalityRatioLeBottomPairsStatement
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraRest
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfTheta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_dc.hex_b1.Thm_Formalism_MainNotions_ShortIntervalPrimes_exists_prime_mem
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_cb.hex_1b.Thm_GlobalTheory_GridPlaces_exists_prime_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_InertParity_FiniteOrder_exists_prime_mem
import Theorems.hex_db.hex_2c.Thm_GlobalTheory_InertTrivial_exists_prime_mem
import Theorems.hex_2a.hex_9f.Thm_GlobalTheory_LevelRamif_exists_prime_mem
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_NearerNeighbour_exists_prime_mem
import Theorems.hex_d5.hex_82.Thm_GlobalTheory_PlaceInt_LocBasis_exists_prime_mem
import Theorems.hex_fc.hex_34.Thm_GlobalTheory_PrimeMembershipExistence_exists_prime_mem
import Theorems.hex_8b.hex_fd.Thm_GlobalTheory_RatEquiv_exists_prime_mem
import Theorems.hex_0a.hex_74.Thm_GlobalTheory_SplitVacMove_exists_prime_mem
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_UnrKill_exists_prime_mem
import Theorems.hex_54.hex_78.Thm_GlobalTheory_VacInertMove_exists_prime_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.BotConstPf
namespace GlobalTheory.SqTop.BotConstPf
theorem _root_.solution {K : Type} [Field K] [NumberField K] (w : Formalism.PairingDivisionLocalBalance.Pl K) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  first
  | exact @_root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem
  | exact _root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem
  | (apply _root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.PrimeMembershipExistence.exists_prime_mem ..)
end GlobalTheory.SqTop.BotConstPf
