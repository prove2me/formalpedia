-- Prove2me | Theorems.hex_1c.hex_8a.Thm_CountingLinExt33_ram_drain_interval
-- name    : CountingLinExt33.ram_drain_interval
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:04:14.124152+00:00
-- url     : https://prove2.me/theorems/1c8a2e9b-4ca9-542b-bfb6-bb168e7125f0
-- title:
--   Clearing and summing a contiguous interval on the logarithmic-cost RAM
-- statement:
--   The base address and interval length are in registers 0 and 1, and the base is at least 8. There is a relocatable block of twelve instructions that clears the interval, places the sum of its original entries in register 6, and preserves registers 0 and 1 and all other addresses at least 8. It falls through to the continuation after exactly $6+7L$ steps, where $L$ is the interval length.
--
--   If $B$ bounds the interval endpoint, the continuation address and the sum of the original entries, its logarithmic cost is at most $(42+49L) \operatorname{logLen}(B)$. The prefix and continuation may be arbitrary.
-- source:
--   A RAM subroutine for clearing and summing the layer tables used in Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.3–3.4, pp. 4–6 (manuscript SHA-256 39412ca809373354a3204902e557fcbbf0ccc309475c4497e8c25ee9ef151825). The verified block is a new formalization in the published MinrankTW_RAM model and reuses the run composition lemmas from Prove2Me submission e5be67d2-7830-41a2-a56d-662da3663a87.

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open MinrankTW
open scoped BigOperators

namespace CountingLinExt33

theorem ram_drain_interval :
    ∃ drain : ℕ → List Instr, (∀ e, (drain e).length = 12) ∧
    ∀ (head suffix : List Instr) (m : ℕ → ℕ) (B : ℕ),
      8 ≤ m 0 → head.length + 12 ≤ B → m 0 + m 1 ≤ B →
      (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ≤ B →
      let prog := (head ++ drain head.length) ++ suffix
      let o := run prog ⟨head.length,m⟩ (6+7*m 1)
      o.pc = head.length + 12 ∧ o.mem 6 = (∑ i ∈ Finset.range (m 1), m (m 0 + i)) ∧
      (∀ i < 2, o.mem i = m i) ∧
      (∀ i, m 0 ≤ i → i < m 0 + m 1 → o.mem i = 0) ∧
      (∀ i, 8 ≤ i → (i < m 0 ∨ m 0 + m 1 ≤ i) → o.mem i = m i) ∧
      runCost prog ⟨head.length,m⟩ (6+7*m 1) ≤ (42+49*m 1)*logLen B := by sorry
end CountingLinExt33
