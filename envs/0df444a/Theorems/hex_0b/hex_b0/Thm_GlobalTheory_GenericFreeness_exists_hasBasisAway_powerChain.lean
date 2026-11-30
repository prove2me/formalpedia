-- Prove2me | Theorems.hex_0b.hex_b0.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_powerChain
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_powerChain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:48:04.263802+00:00
-- url     : https://prove2.me/theorems/0bb01254-fc8e-583a-9e33-480250f5436f
-- title:
--   Generic Freeness: exists has Basis Away power Chain
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away power Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L229-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L229-L263

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_powerChain [IsDomain R] (t : Module.End T M) (N : Submodule T M)
    [IsNoetherian T N]
    (H : ∀ K : Submodule T N, ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R (N ⧸ K)) ⊤) :
    ∃ a : R, a ≠ 0 ∧
      HasBasisAway a (N.restrictScalars R) (⨆ d, (powerChain t N d).restrictScalars R) := by sorry
