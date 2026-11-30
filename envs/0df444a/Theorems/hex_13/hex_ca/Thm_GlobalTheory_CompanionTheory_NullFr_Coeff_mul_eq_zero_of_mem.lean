-- Prove2me | Theorems.hex_13.hex_ca.Thm_GlobalTheory_CompanionTheory_NullFr_Coeff_mul_eq_zero_of_mem
-- name    : GlobalTheory.CompanionTheory.NullFr.Coeff.mul_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:02.792255+00:00
-- url     : https://prove2.me/theorems/13cab43e-74d3-5208-98eb-e48ccff2ee8c
-- title:
--   Coeff: mul eq zero of mem
-- statement:
--   The Coeff construction uses the mul eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDependentColumn.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDependentColumn.lean#L10-L13

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_e9.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDependentColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.Coeff
variable {A : Type} [CommRing A]

theorem GlobalTheory.CompanionTheory.NullFr.Coeff.mul_eq_zero_of_mem {f : A} (hf : f * f = f) {x : A}
    (hx : x ∈ Ideal.span ({1 - f} : Set A)) : f * x = 0 := by sorry
