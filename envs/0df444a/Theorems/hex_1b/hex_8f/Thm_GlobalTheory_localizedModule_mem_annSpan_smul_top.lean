-- Prove2me | Theorems.hex_1b.hex_8f.Thm_GlobalTheory_localizedModule_mem_annSpan_smul_top
-- name    : GlobalTheory.localizedModule_mem_annSpan_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:09.541082+00:00
-- url     : https://prove2.me/theorems/1b8f4a62-f1ad-5b4b-8ec4-4207642c006d
-- title:
--   Global Theory: localized Module mem ann Span smul top
-- statement:
--   The Global Theory construction uses the localized Module mem ann Span smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedModuleMemAnnSpanSmulTop.lean#L7-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedModuleMemAnnSpanSmulTop.lean#L7-L43

import Mathlib
import Definitions.hex_2c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.localizedModule_mem_annSpan_smul_top (D : Type) [CommRing D] (S : Submonoid D) (x : D)
    (N : Type 1) [AddCommGroup N] [Module D N]
    (h : ∀ n : N, x • n = 0 → n ∈ Ideal.span {a : D | x * a = 0} • (⊤ : Submodule D N)) :
    ∀ n : LocalizedModule S N, algebraMap D (Localization S) x • n = 0 →
      n ∈ Ideal.span {a : Localization S | algebraMap D (Localization S) x * a = 0} •
        (⊤ : Submodule (Localization S) (LocalizedModule S N)) := by sorry
