-- Prove2me | solution 1 for GlobalTheory.CoefSpace.conj_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:45.363479+00:00
-- url     : https://prove2.me/submissions/c30ce29b-8371-4572-bdbb-9f844b32c86d

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Matrix
namespace GlobalTheory.CoefSpace
theorem _root_.solution {n : ℕ} {B k : GL (Fin n) ℂ}
    (hk : (k : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ((B⁻¹ * k * B : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      Formalism.QuantumDeterminants.UH ((B : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ)) := by
  have h : (k : Matrix (Fin n) (Fin n) ℂ)ᴴ * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk
  have e : (B : Matrix (Fin n) (Fin n) ℂ) * ((B⁻¹ * k * B : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = k * B := by
    rw [← Units.val_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, Units.val_mul]
  show _ * _ * _ = _
  rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_assoc, e, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (k : Matrix (Fin n) (Fin n) ℂ), h, Matrix.one_mul]
end GlobalTheory.CoefSpace
