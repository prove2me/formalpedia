-- Prove2me | Theorems.hex_3e.hex_95.Thm_PiNormality_ClearedRows_cleared_entry_expansion
-- name    : PiNormality.ClearedRows.cleared_entry_expansion
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:16:00.535502+00:00
-- url     : https://prove2.me/theorems/3e95f2f3-a147-5bcf-b9cc-188b9c91d894
-- title:
--   Finite label expansion after clearing an entry
-- statement:
--   Clearing the denominators of an interpolation entry gives a finite sum indexed by monomial and degree labels. Each summand separates a row scalar, a column coordinate, and the shared-base power determined by the exponent cost difference.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L234-L271

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedRows

theorem PiNormality.ClearedRows.cleared_entry_expansion {m : ℕ} (b : ℕ) (hb : b ≠ 0) (n : Fin m → ℕ)
    (p : Fin m → ℤ) (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      ((∏ i, ((b : ℂ) ^ n i) ^ α i) / (∏ i, ((b : ℂ) ^ n i) ^ β i)) *
      entry (fun i => 2 * Complex.I * (p i : ℂ) / ((b : ℂ) ^ n i))
        (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((b : ℂ) ^ (cost n a - cost n β) * clearedScalar T e β s a l) *
        vectorCoordinate p j a l h α := by sorry
