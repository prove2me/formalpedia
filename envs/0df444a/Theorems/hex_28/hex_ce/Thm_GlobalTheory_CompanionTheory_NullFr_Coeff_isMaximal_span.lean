-- Prove2me | Theorems.hex_28.hex_ce.Thm_GlobalTheory_CompanionTheory_NullFr_Coeff_isMaximal_span
-- name    : GlobalTheory.CompanionTheory.NullFr.Coeff.isMaximal_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:11.379678+00:00
-- url     : https://prove2.me/theorems/28cedfd0-0c74-5d84-8916-b776160617aa
-- title:
--   Coeff: is Maximal span
-- statement:
--   The Coeff construction uses the is Maximal span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDependentColumn.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDependentColumn.lean#L19-L29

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

theorem GlobalTheory.CompanionTheory.NullFr.Coeff.isMaximal_span {f : A} (hf : IsFieldIdem f) :
    (Ideal.span ({1 - f} : Set A)).IsMaximal := by sorry
