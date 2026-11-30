-- Prove2me | Theorems.hex_17.hex_d6.Thm_GlobalTheory_AlmostEt_QDer_exists_qDer
-- name    : GlobalTheory.AlmostEt.QDer.exists_qDer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:39.328895+00:00
-- url     : https://prove2.me/theorems/17d6a165-1491-5936-b111-c4319806f86c
-- title:
--   QDer: exists q Der
-- statement:
--   The QDer construction uses the exists q Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionQDerivationModIntegralClosure.lean#L103-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionQDerivationModIntegralClosure.lean#L103-L131

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatibleStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.QDer
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.QDer.exists_qDer (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω]
    (hC : IsClo p Ω) (T : Tower p Ω) :
    ∃ D : (integralClosure (O0 p) Ω) → Frac p Ω, IsDerOn (towerAlg T) D ∧
      ∀ m : ℕ, D (zS T m) = 0 ∧ D (qS T m) = Submodule.Quotient.mk (T.qq m / (p : Ω) ^ m) := by sorry
