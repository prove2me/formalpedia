-- Prove2me | Theorems.hex_44.hex_0c.Thm_GlobalTheory_EmbSepUnram_norm_sub_int_le
-- name    : GlobalTheory.EmbSepUnram.norm_sub_int_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:02:14.302409+00:00
-- url     : https://prove2.me/theorems/440c420a-4656-503f-b211-c986209edc50
-- title:
--   Emb Sep Unram: norm sub int le
-- statement:
--   The Emb Sep Unram construction uses the norm sub int le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOfMemSq.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOfMemSq.lean#L15-L19

import Mathlib
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfMemSq
import Theorems.hex_fa.hex_24.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_mem_primeOf
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_natCast_mem_primeOf
import Theorems.hex_d2.hex_f8.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.EmbSepUnram
open GlobalTheory.Proof.IdempotentLatticeSequence (primeOf mem_primeOf primeOf_isMaximal natCast_mem_primeOf norm_int_le)
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EmbSepUnram.norm_sub_int_le {E : Type} [Field E] (φ ψ : E →+* ℂ_[p]) (y : 𝓞 E) : ‖φ (y : E) - ψ (y : E)‖ ≤ 1 := by sorry
