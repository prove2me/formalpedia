-- Prove2me | solution 2 for UpperTheory.FlipInt.chiZ_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:19.05427+00:00
-- url     : https://prove2.me/submissions/07943ec1-3edb-40be-9985-a294005da362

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
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero
import Theorems.hex_ab.hex_c6.Thm_UpperTheory_FlipInt_chiZ_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_63.hex_20.Thm_GlobalTheory_SplitFlip_apow_of_valuation_eq_one
import Theorems.hex_03.hex_66.Thm_GlobalTheory_SplitFlip_valuation_gdet_of_mem_KO
import Theorems.hex_d1.hex_7e.Thm_UpperTheory_isIntegral_unitChar_of_conductor_le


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
namespace UpperTheory.FlipInt
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {ϖ : kˣ} {e : ℕ} {ν : kˣ →* ℂˣ} (hϖ : IsUnif ϖ)
    (hν : CondLE ϖ e ν) (q : ℕ) (z : ℂ) {u : GL n k} (hu : u ∈ KO k n) : chiZ ν z (gdet u) ∈ Lo q 0 := by
  have h := valuation_gdet_of_mem_KO hu
  rw [chiZ_apply, apow_of_valuation_eq_one h, mul_one]
  exact Lo_zero (UpperTheory.isIntegral_unitChar_of_conductor_le ϖ e ν hϖ hν _ h)
end UpperTheory.FlipInt
