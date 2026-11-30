-- Prove2me | Theorems.hex_3f.hex_6c.Thm_GlobalTheory_MaxIdealTensorPadic_conjT_conjT
-- name    : GlobalTheory.MaxIdealTensorPadic.conjT_conjT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:41.206502+00:00
-- url     : https://prove2.me/theorems/3f6cfc2e-928d-45c1-a49d-ffdaccf3f337
-- title:
--   Max Ideal Tensor Padic: conj T conj T
-- statement:
--   The Max Ideal Tensor Padic construction uses the conj T conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSigmaLiftW.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSigmaLiftW.lean#L14-L18

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxIdealTensorPadic
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.MaxIdealTensorPadic.conjT_conjT (y : ℚ_[p] ⊗[ℚ] G.F) : conjT G.F ℚ_[p] (conjT G.F ℚ_[p] y) = y := by sorry
