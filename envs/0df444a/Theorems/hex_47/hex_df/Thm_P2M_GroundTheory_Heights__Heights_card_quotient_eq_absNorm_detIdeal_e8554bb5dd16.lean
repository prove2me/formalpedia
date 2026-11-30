-- Prove2me | Theorems.hex_47.hex_df.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
-- name    : P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:25.578314+00:00
-- url     : https://prove2.me/theorems/47df72e2-d379-4440-8631-2b7ff756874b
-- title:
--   P2 M Ground Theory Heights  Heights card quotient eq abs Norm det Ideal e8554bb5dd16: P2 M Ground Theory Heights  Heights card quotient eq abs Norm det Ideal e8554bb5dd16
-- statement:
--   The P2 M Ground Theory Heights  Heights card quotient eq abs Norm det Ideal e8554bb5dd16 construction uses the P2 M Ground Theory Heights  Heights card quotient eq abs Norm det Ideal e8554bb5dd16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L229-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L229-L242

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16 :
    ∀ (r : ℕ) (E : Submodule (𝓞 K) (Fin r → 𝓞 K)),
      Nat.card ((Fin r → 𝓞 K) ⧸ E) = Ideal.absNorm (detIdeal E)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«card_quotient_eq_absNorm_detIdeal» := P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
