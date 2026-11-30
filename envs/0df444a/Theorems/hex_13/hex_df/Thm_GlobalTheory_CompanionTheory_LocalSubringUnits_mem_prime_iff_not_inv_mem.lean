-- Prove2me | Theorems.hex_13.hex_df.Thm_GlobalTheory_CompanionTheory_LocalSubringUnits_mem_prime_iff_not_inv_mem
-- name    : GlobalTheory.CompanionTheory.LocalSubringUnits.mem_prime_iff_not_inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:36.415712+00:00
-- url     : https://prove2.me/theorems/13df6181-ed8d-4cad-9900-39f55e573a8b
-- title:
--   Local Subring Units: mem prime iff not inv mem
-- statement:
--   The Local Subring Units construction uses the mem prime iff not inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeMemIffNotUnitLocalization.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeMemIffNotUnitLocalization.lean#L5-L28

import Mathlib
import Definitions.hex_81.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalSubringUnits

theorem GlobalTheory.CompanionTheory.LocalSubringUnits.mem_prime_iff_not_inv_mem :
    ∀ {K : Type} [Field K] (T : Subring K) (P : Ideal T) (_ : P.IsPrime) (t : T),
      t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ (LocalSubring.ofPrime T P).toSubring) := by sorry
