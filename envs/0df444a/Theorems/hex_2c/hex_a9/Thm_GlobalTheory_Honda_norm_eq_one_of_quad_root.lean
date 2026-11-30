-- Prove2me | Theorems.hex_2c.hex_a9.Thm_GlobalTheory_Honda_norm_eq_one_of_quad_root
-- name    : GlobalTheory.Honda.norm_eq_one_of_quad_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:03:32.399664+00:00
-- url     : https://prove2.me/theorems/2ca93d36-8fab-5264-ba19-17109e905c7a
-- title:
--   Honda: norm eq one of quad root
-- statement:
--   The Honda construction uses the norm eq one of quad root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CmMultiplierIntegralSeriesAtInertPrimeProof.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CmMultiplierIntegralSeriesAtInertPrimeProof.lean#L15-L38

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_72.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupMulByIntegralOfKernelPrimeToLStatement
import Definitions.hex_08.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaKSqSubSelfAddEqZeroStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHomotheticPeriodPairLatticeStatement
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmMultiplierIntegralSeriesAtInertPrimeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
open GlobalTheory GlobalTheory.Honda

theorem GlobalTheory.Honda.norm_eq_one_of_quad_root {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (N : ℕ) (hN : ¬ l ∣ N)
    (hx : x ^ 2 - x + (N : ℂ_[l]) = 0) : ‖x‖ = 1 := by sorry
