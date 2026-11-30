-- Prove2me | Theorems.hex_14.hex_78.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_evalAt_tmul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.evalAt_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:20.141412+00:00
-- url     : https://prove2.me/theorems/14782397-4a0b-4e8e-920d-423a261a3576
-- title:
--   Integral Part Decomposition: eval At tmul
-- statement:
--   The Integral Part Decomposition construction uses the eval At tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L91-L92

import Mathlib
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.evalAt_tmul (σ : E →+* C) (a : E) (x : C) : evalAt σ (a ⊗ₜ[ℚ] x) = σ a * x := by sorry
