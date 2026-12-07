-- Prove2me | solution 1 for GlobalTheory.FockInclHarm.harmTy_map_polIncl_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:03:57.553481+00:00
-- url     : https://prove2.me/submissions/817fffe2-30da-4e9c-a8ba-b24154a95a9a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_da.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLe
import Theorems.hex_39.hex_91.Thm_GlobalTheory_FockInclHarm_fockAct1_polIncl
import Theorems.hex_be.hex_70.Thm_GlobalTheory_FockInclHarm_isPC_submatrix
import Theorems.hex_e4.hex_0f.Thm_GlobalTheory_FockInclHarm_minusPart_polIncl
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
noncomputable section
open GlobalTheory GlobalTheory.FockInclHarm
open MvPolynomial
namespace GlobalTheory.FockInclHarm
theorem _root_.solution : ∀ (P Q R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (x : ℚ),
    (harmTy P Q R S x).map (polIncl P Q r₀ s₀).toLinearMap ≤ harmTy P Q (R + 1) (S + 1) x := by
  intro P Q R S r₀ s₀ x
  rw [harmTy, Submodule.map_span_le]
  rintro f ⟨hf1, hf2⟩
  have hf1' : ∀ Z : Mat R S, IsPC Z → minusPart (fockAct2 P Q R S Z) f = 0 := hf1
  apply Submodule.subset_span
  refine ⟨?_, ?_⟩
  · intro Z hZ
    show minusPart _ (polIncl P Q r₀ s₀ f) = 0
    rw [minusPart_polIncl r₀ s₀ hZ, hf1' _ (isPC_submatrix r₀ s₀ hZ), map_zero]
  · intro X hX
    show fockAct1 P Q (R + 1) (S + 1) X (polIncl P Q r₀ s₀ f) = _ • polIncl P Q r₀ s₀ f
    rw [fockAct1_polIncl r₀ s₀ hX, hf2 X hX, map_smul]
end GlobalTheory.FockInclHarm
