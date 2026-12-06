-- Prove2me | Theorems.hex_12.hex_00.Thm_GlobalTheory_ArchRec_PairTensor_exists_finiteDimensional_kill
-- name    : GlobalTheory.ArchRec.PairTensor.exists_finiteDimensional_kill
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:11:23.849136+00:00
-- url     : https://prove2.me/theorems/1200fe8d-db27-5d76-a2f2-987b2708a539
-- title:
--   Pair Tensor: exists finite Dimensional kill
-- statement:
--   The Pair Tensor construction uses the exists finite Dimensional kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingTensor.lean#L73-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingTensor.lean#L73-L117

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingTensor
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_07.hex_c4.Thm_GlobalTheory_InvPairingTensor_exists_finiteDimensional_kill
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_InvPairingTensor_exists_frame
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_InvPairingTensor_exists_real_parts
import Theorems.hex_05.hex_48.Thm_GlobalTheory_InvPairingTensor_inner_act_skew
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.PairTensor
open GlobalTheory.InvPairingTensor (exists_real_parts inner_act_skew exists_frame)
variable {p q : ℕ} {T : GrpData p q} (R : DSRep T)
variable {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (a : Mat p q →ₗ[ℂ] Module.End ℂ W)

theorem GlobalTheory.ArchRec.PairTensor.exists_finiteDimensional_kill (ha : IsGK a) (hA : AdmGK R.HK)
    (B : W →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] U) (hB : PInv a R B) (P : W) :
    ∃ E : Submodule ℂ R.HK.V, FiniteDimensional ℂ E ∧
      ∀ y, (∀ x ∈ E, inner ℂ (R.ι y) (R.ι x) = 0) → B P y = 0 := by sorry
