-- Prove2me | Theorems.hex_44.hex_9f.Thm_GlobalTheory_SplitDP_th_comp
-- name    : GlobalTheory.SplitDP.th_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:07:26.376179+00:00
-- url     : https://prove2.me/theorems/449f65fc-a0d6-563a-9b83-6b2e98a2d660
-- title:
--   Split DP: th comp
-- statement:
--   The Split DP construction uses the th comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L249-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L249-L254

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}

theorem GlobalTheory.SplitDP.th_comp (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) :
    ∀ x ∈ algebraMap B P '' (J : Set B) ∪ (𝔞 : Set P), ∀ m n : ℕ, n ≠ 0 →
      th δ ε η m (th δ ε η n x) = (m.uniformBell n : P) * th δ ε η (m * n) x := by sorry
