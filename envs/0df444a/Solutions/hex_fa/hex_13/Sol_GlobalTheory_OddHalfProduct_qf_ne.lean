-- Prove2me | solution 1 for GlobalTheory.OddHalfProduct.qf_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:11.905961+00:00
-- url     : https://prove2.me/submissions/0b1121e7-34aa-45c4-b566-f334ee02fe6b

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.OddHalfProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.OddHalfProduct
theorem _root_.solution (L : PeriodPair) (y ω : ℂ) : qf L y ω ≠ 0 := by
  unfold qf semiChar
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  split_ifs <;> norm_num
end GlobalTheory.OddHalfProduct
