-- Prove2me | Theorems.hex_05.hex_a6.Thm_GlobalTheory_InjHol_padZero_injective
-- name    : GlobalTheory.InjHol.padZero_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:38.875051+00:00
-- url     : https://prove2.me/theorems/05a61fd2-f2ed-50aa-b3cd-365f51ac234b
-- title:
--   Inj Hol: pad Zero injective
-- statement:
--   The Inj Hol construction uses the pad Zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L16-L20

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.InjHol

theorem GlobalTheory.InjHol.padZero_injective {m n : ℕ} (hmn : m ≤ n) : Function.Injective (padZero m n) := by sorry
