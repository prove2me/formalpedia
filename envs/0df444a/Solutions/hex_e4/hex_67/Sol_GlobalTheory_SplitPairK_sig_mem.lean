-- Prove2me | solution 1 for GlobalTheory.SplitPairK.sig_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:59:32.634804+00:00
-- url     : https://prove2.me/submissions/74a85495-6e5a-4cfc-9515-ce4faa39f7e8

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_0d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WBEqPrimeComap
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommTensCastRSymmMap
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_a8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactOfTrivialOffSplitPair
import Theorems.hex_a9.hex_4b.Thm_GlobalTheory_SplitPairK_hAf_move
import Theorems.hex_b9.hex_03.Thm_GlobalTheory_SplitPairK_hAf_smul_right
import Theorems.hex_45.hex_82.Thm_GlobalTheory_SplitPairK_hAf_smul_left
import Theorems.hex_c3.hex_14.Thm_GlobalTheory_SplitPairK_hAf_sub_right
import Theorems.hex_9a.hex_be.Thm_GlobalTheory_SplitPairK_hAf_sub_left
import Theorems.hex_45.hex_44.Thm_GlobalTheory_SplitPairK_eps_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_31.hex_1f.Thm_GlobalTheory_AdelicLattice_adelicLattice_selfDual
import Theorems.hex_9c.hex_40.Thm_GlobalTheory_RowLev_hAf_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.SplitPairK
open Matrix Formalism.MainNotions.S GlobalTheory.RowLev
open scoped TensorProduct
variable (I : AutInst)
namespace GlobalTheory.SplitPairK
theorem _root_.solution {β₀ : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)} (hβ : Formalism.L2.DIV.IsFrame β₀ I.L)
    {ε : I.E ⊗[I.F] Af I.F} (hεi : ε ∈ IntAf I.F I.E) (x : I.Gf)
    (hxi : ∀ i j, ε * ((β₀⁻¹ * ((x⁻¹ : I.Gf) : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) * β₀ : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) :
      Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) i j ∈ IntAf I.F I.E)
    {y : Fin I.n → I.E ⊗[I.F] Af I.F} (hy : y ∈ I.Lf) :
    sigA I ε • ((I.fmat x - 1) *ᵥ y) ∈ I.Lf := by
  rw [GlobalTheory.AdelicLattice.adelicLattice_selfDual]
  intro y' hy'
  have h1 := eps_mem I hβ hεi x⁻¹ hxi hy'
  have h2 := (GlobalTheory.AdelicLattice.adelicLattice_selfDual I y).1 hy _ h1
  have e : hAf I y' (sigA I ε • ((I.fmat x - 1) *ᵥ y)) = hAf I (ε • ((I.fmat x⁻¹ - 1) *ᵥ y')) y := by
    rw [hAf_smul_right, hAf_smul_left, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, hAf_sub_right,
      hAf_sub_left, hAf_move]
  rw [e]
  exact h2
end GlobalTheory.SplitPairK
