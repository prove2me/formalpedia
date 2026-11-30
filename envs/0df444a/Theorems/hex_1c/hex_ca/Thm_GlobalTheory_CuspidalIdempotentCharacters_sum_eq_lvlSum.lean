-- Prove2me | Theorems.hex_1c.hex_ca.Thm_GlobalTheory_CuspidalIdempotentCharacters_sum_eq_lvlSum
-- name    : GlobalTheory.CuspidalIdempotentCharacters.sum_eq_lvlSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:23.658793+00:00
-- url     : https://prove2.me/theorems/1cca892c-96e7-5bac-a769-3b0a062d4f42
-- title:
--   Cuspidal Idempotent Characters: sum eq lvl Sum
-- statement:
--   The Cuspidal Idempotent Characters construction uses the sum eq lvl Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L21-L25

import Mathlib
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspidalIdempotentCharacters
open Formalism.L2.DIV GlobalTheory.FinGL NumberField

theorem GlobalTheory.CuspidalIdempotentCharacters.sum_eq_lvlSum {E : Type} [Field E] [NumberField E] {Pg : Finset (Pl E)} {r : ℕ} {K : Type} [Field K]
    (P : LevelP Pg r K) (χ : G0 Pg r → K) (i : Fintype P.H) :
    ∑ h : P.H, χ (h : G0 Pg r) * (((P.chi h)⁻¹ : Kˣ) : K) = GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.lvlSum P χ := by sorry
