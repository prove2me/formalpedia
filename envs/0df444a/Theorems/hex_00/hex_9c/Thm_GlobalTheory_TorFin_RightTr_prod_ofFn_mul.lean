-- Prove2me | Theorems.hex_00.hex_9c.Thm_GlobalTheory_TorFin_RightTr_prod_ofFn_mul
-- name    : GlobalTheory.TorFin.RightTr.prod_ofFn_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:13:27.823133+00:00
-- url     : https://prove2.me/theorems/009cbce1-6510-583b-b8ea-7f154d2c4062
-- title:
--   Right Tr: prod of Fn mul
-- statement:
--   The Right Tr construction uses the prod of Fn mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L75-L83

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}

theorem GlobalTheory.TorFin.RightTr.prod_ofFn_mul (c : G) : ∀ (k : ℕ) (x y : Fin k → G), (∀ i, x i * c = c * y i) →
    (List.ofFn x).prod * c = c * (List.ofFn y).prod := by sorry
