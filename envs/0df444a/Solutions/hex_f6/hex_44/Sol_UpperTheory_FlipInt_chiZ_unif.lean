-- Prove2me | solution 1 for UpperTheory.FlipInt.chiZ_unif
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:15.431669+00:00
-- url     : https://prove2.me/submissions/c3f2341b-39be-40fb-b521-40ae8a9adcb2

import Mathlib
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_5d.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
import Definitions.hex_97.hex_99.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrame
import Definitions.hex_f5.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralUnitCharOfConductorLe
import Definitions.hex_05.hex_ee.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolSelfEqOneOfOpenSubgroupLeKO
import Definitions.hex_a7.hex_21.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSumBlockTransposeInvEq
import Definitions.hex_04.hex_e2.Def_Development_AutomorphicArithmetic_DivisorFrames_NuDetMulSliceBBlockAction
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensorStatement
import Definitions.hex_6a.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipInt
import Theorems.hex_ab.hex_61.Thm_GlobalTheory_SplitFlip_IsUnif_apow_eq
import Theorems.hex_11.hex_96.Thm_GlobalTheory_SplitFlip_apow_inv
import Theorems.hex_78.hex_d4.Thm_UpperTheory_FlipInt_Lo_mono
import Theorems.hex_f5.hex_fe.Thm_UpperTheory_FlipInt_Lo_mul
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero
import Theorems.hex_70.hex_d5.Thm_UpperTheory_FlipInt_mem_Lo
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
open UpperTheory UpperTheory.FlipInt
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
omit [MeasurableSpace k] [BorelSpace k]
theorem solution {ν : kˣ →* ℂˣ} {ϖ : kˣ} (hϖ : IsUnif ϖ) (hq : resCard k ≠ 0) {B : ℕ} (d : ℕ)
    (h1 : (ν ϖ : ℂ) ∈ Lo (resCard k) B) (h2 : (ν ϖ⁻¹ : ℂ) ∈ Lo (resCard k) B) :
    chiZ ν ((d : ℂ) / 2) ϖ⁻¹ ∈ Lo (resCard k) (B + d) ∧ chiZ ν ((d : ℂ) / 2) ϖ ∈ Lo (resCard k) (B + d) := by
  have hq' : (resCard k : ℂ) ≠ 0 := by exact_mod_cast hq
  have hi : IsIntegral ℤ (resCard k : ℂ) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (resCard k : ℤ))
  have hs : ((resCard k : ℂ) ^ ((d : ℂ) / 2)) ^ 2 = (resCard k : ℂ) ^ d := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast]; congr 1; push_cast; ring
  have h3 : IsIntegral ℤ ((resCard k : ℂ) ^ ((d : ℂ) / 2)) := IsIntegral.of_pow two_pos (by rw [hs]; exact hi.pow d)
  refine ⟨Lo_mul h2 ?_, Lo_mul h1 ?_⟩
  · rw [apow_inv, hϖ.apow_eq, neg_neg]
    exact Lo_mono (Lo_zero h3) (Nat.zero_le _)
  · rw [hϖ.apow_eq, mem_Lo, ← hs, Complex.cpow_neg, sq, mul_assoc,
      mul_inv_cancel₀ ((Complex.cpow_ne_zero_iff).2 (Or.inl hq')), mul_one]
    exact h3
