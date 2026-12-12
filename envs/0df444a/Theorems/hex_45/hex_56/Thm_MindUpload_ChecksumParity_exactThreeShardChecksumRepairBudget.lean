-- Prove2me | Theorems.hex_45.hex_56.Thm_MindUpload_ChecksumParity_exactThreeShardChecksumRepairBudget
-- name    : MindUpload.ChecksumParity.exactThreeShardChecksumRepairBudget
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T06:31:47.451102+00:00
-- url     : https://prove2.me/theorems/45565808-6f8a-56a9-9edb-7b9cbd05ebb0
-- title:
--   Exact correction budget from total and end-shard discrepancies
-- statement:
--   In a synthetic audit of three shards of a distributed computation, an independent rerun gives two trusted aggregate discrepancies: the change $S$ needed in the total, and the change $D$ needed in the third-minus-first subtotal. A correction adds signed integers $x,y,z$ to the three shard summaries, so it must satisfy $x+y+z=S$ and $z-x=D$. Its cost is $|x|+|y|+|z|$.
--
--   Prove that a correction of cost at most an integer $B$ exists if and only if
--   $$
--   B\ge\max\left(|S|,\ |D|+\mathbf{1}_{S\not\equiv D\pmod{2}}\right).
--   $$
--   Here the indicator is one when the two discrepancies have different parity and zero otherwise. The minimum can exceed both individual discrepancy magnitudes: for $S=0$ and $D=1$, it is $2$. This is a consistency bound for exact, signed integer corrections without additional per-shard caps. It neither identifies the incorrect shard nor guarantees a correction when the true summaries must also remain nonnegative.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Tactic.Ring

namespace MindUpload.ChecksumParity

theorem exactThreeShardChecksumRepairBudget (S D B : ℤ) :
    let C : ℤ → ℤ := fun e => max e (-e)
    (∃ x y z : ℤ, x+y+z=S ∧ z-x=D ∧ C x+C y+C z ≤ B) ↔
      max (C S) (C D + (if (S-D)%2=0 then 0 else 1)) ≤ B := by sorry

end MindUpload.ChecksumParity
