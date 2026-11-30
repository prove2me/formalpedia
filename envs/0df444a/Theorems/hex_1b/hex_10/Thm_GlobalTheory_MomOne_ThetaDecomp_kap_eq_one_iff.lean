-- Prove2me | Theorems.hex_1b.hex_10.Thm_GlobalTheory_MomOne_ThetaDecomp_kap_eq_one_iff
-- name    : GlobalTheory.MomOne.ThetaDecomp.kap_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:30.24559+00:00
-- url     : https://prove2.me/theorems/1b1050f7-4c36-4d5b-9d00-14bdaa3f0c11
-- title:
--   Theta Decomp: kap eq one iff
-- statement:
--   The Theta Decomp construction uses the kap eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean#L62-L74

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp

theorem GlobalTheory.MomOne.ThetaDecomp.kap_eq_one_iff {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ) :
    kap Hm x y = 1 ↔ ∃ k : ℤ, (hf Hm x y).im = k := by sorry
