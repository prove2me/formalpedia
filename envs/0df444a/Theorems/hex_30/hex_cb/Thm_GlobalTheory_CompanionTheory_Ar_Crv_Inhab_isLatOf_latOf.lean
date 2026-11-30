-- Prove2me | Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isLatOf_latOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:59:05.827021+00:00
-- url     : https://prove2.me/theorems/30cbb2d3-cd42-4e36-8dfa-15f5d6afc294
-- title:
--   Inhab: is Lat Of lat Of
-- statement:
--   The Inhab construction uses the is Lat Of lat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L358-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L358-L359

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isLatOf_latOf (i : C.I) {n : ℕ} (b : Module.Basis (Fin n) K V) :
    IsLatOf C i b (latOf C i b) := by sorry
