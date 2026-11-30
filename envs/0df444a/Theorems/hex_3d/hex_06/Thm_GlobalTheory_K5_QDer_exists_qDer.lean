-- Prove2me | Theorems.hex_3d.hex_06.Thm_GlobalTheory_K5_QDer_exists_qDer
-- name    : GlobalTheory.K5.QDer.exists_qDer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:00:59.104456+00:00
-- url     : https://prove2.me/theorems/3d06dea4-67c5-5bd2-8086-3897c53c6a6f
-- title:
--   QDer: exists q Der
-- statement:
--   The QDer construction uses the exists q Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQDerivationCompletionZp.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQDerivationCompletionZp.lean#L58-L60

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_88.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QDer
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.QDer.exists_qDer : ∀ (p : ℕ) [Fact p.Prime], ∃ D : Derivation ℤ (O0 p) (O0 p), D (qO p) = qO p ∧
    ∀ r : ℤ_[p], D (algebraMap ℤ_[p] (O0 p) r) = 0 := by sorry
