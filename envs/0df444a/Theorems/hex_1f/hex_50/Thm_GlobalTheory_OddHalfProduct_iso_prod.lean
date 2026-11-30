-- Prove2me | Theorems.hex_1f.hex_50.Thm_GlobalTheory_OddHalfProduct_iso_prod
-- name    : GlobalTheory.OddHalfProduct.iso_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:35.706798+00:00
-- url     : https://prove2.me/theorems/1f5023f7-8210-4b8d-a3d8-04874b919d0c
-- title:
--   Odd Half Product: iso prod
-- statement:
--   The Odd Half Product construction uses the iso prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L44-L56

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

theorem GlobalTheory.OddHalfProduct.iso_prod (L : PeriodPair) (n : ℕ) (S : Finset ℂ) (hn : (n : ℂ) ≠ 0) (hst : MulStable L n)
    (hS : IsKerReps L n S) (hev : Even S.card) (w : ℂ) :
    (∏ P ∈ S, sgStar L P ^ 2) * sgStar L (n * w) ^ 2
      = (n : ℂ) ^ 2 * (sgStar L w ^ 2 * ∏ P ∈ S, (sgStar L (w + P) * sgStar L (w - P))) := by sorry
