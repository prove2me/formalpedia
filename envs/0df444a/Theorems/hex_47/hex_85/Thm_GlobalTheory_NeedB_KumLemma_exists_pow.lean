-- Prove2me | Theorems.hex_47.hex_85.Thm_GlobalTheory_NeedB_KumLemma_exists_pow
-- name    : GlobalTheory.NeedB.KumLemma.exists_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:33:35.340115+00:00
-- url     : https://prove2.me/theorems/4785ff9b-61c0-4873-942e-d0ae6e282f6a
-- title:
--   Kum Lemma: exists pow
-- statement:
--   The Kum Lemma construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExponentOfGaloisElementIsKummerCharacter.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExponentOfGaloisElementIsKummerCharacter.lean#L18-L27

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.KumLemma
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.NeedB.KumLemma.exists_pow {N : ℕ} [NeZero N] {ζ θ : Ω} (hζ : IsPrimitiveRoot ζ N) (hθ : θ ≠ 0)
    (hN : θ ^ N ∈ Set.range (algebraMap K Ω)) (g : Ω ≃ₐ[K] Ω) :
    ∃ i : ZMod N, g θ = ζ ^ i.val * θ := by sorry
