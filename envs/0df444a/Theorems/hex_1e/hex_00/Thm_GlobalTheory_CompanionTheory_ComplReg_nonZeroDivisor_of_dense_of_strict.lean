-- Prove2me | Theorems.hex_1e.hex_00.Thm_GlobalTheory_CompanionTheory_ComplReg_nonZeroDivisor_of_dense_of_strict
-- name    : GlobalTheory.CompanionTheory.ComplReg.nonZeroDivisor_of_dense_of_strict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:02.069103+00:00
-- url     : https://prove2.me/theorems/1e0085d0-1949-48ee-b94a-bbca8eef4649
-- title:
--   Compl Reg: non Zero Divisor of dense of strict
-- statement:
--   The Compl Reg construction uses the non Zero Divisor of dense of strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonZeroDivisorOfDenseOfStrict.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonZeroDivisorOfDenseOfStrict.lean#L5-L35

import Mathlib
import Definitions.hex_07.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonZeroDivisorOfDenseOfStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ComplReg

theorem GlobalTheory.CompanionTheory.ComplReg.nonZeroDivisor_of_dense_of_strict {B T : Type} [CommRing B] [CommRing T] (π : B)
    (g : B →+* T) (hH : IsHausdorff (Ideal.span {g π}) T)
    (hd : ∀ (M : ℕ) (y : T), ∃ x, y - g x ∈ Ideal.span {g π ^ M})
    (hk : ∀ (M : ℕ) (x : B), g x ∈ Ideal.span {g π ^ M} → x ∈ Ideal.span {π ^ M})
    (hπ : π ∈ nonZeroDivisors B) : g π ∈ nonZeroDivisors T := by sorry
