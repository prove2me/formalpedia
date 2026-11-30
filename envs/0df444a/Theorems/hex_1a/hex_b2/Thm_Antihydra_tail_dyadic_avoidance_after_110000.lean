-- Prove2me | Theorems.hex_1a.hex_b2.Thm_Antihydra_tail_dyadic_avoidance_after_110000
-- name    : Antihydra.tail_dyadic_avoidance_after_110000
-- status  : Open
-- author  : @sammas24
-- created : 2026-11-28T17:05:17.974189+00:00
-- url     : https://prove2.me/theorems/1ab2dfbd-fed4-5cd0-b299-8765daaa4126
-- title:
--   Antihydra dyadic avoidance after the extended verified horizon
-- statement:
--   For the original Antihydra orbit, put $r_n=v_2(H(a_n)-1)$ and $m_n=n+1+r_n$. The remaining tail conjecture is
--
--   $$a_n\equiv2\pmod4,\quad b_n\ge0,\quad m_n>110000\quad\Longrightarrow\quad2^{b_n+4}\nmid(3a_n-2).$$
--
--   The strengthened finite certificate discharges endpoints through 110000. This statement remains an open arithmetic exclusion beyond that horizon; it is not established by finite checking.
-- source:
--   BMO#2 recurrence, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/BeaverMathOlympiad.lean. Computational extension of alon yuval's existing Prove2Me Antihydra.run_block_0 through run_block_3 and nonneg_first_100000; soundness proof adapted from accepted submission 2b7a27b2-0e79-43a8-b190-bd9c35352577 under platform Apache-2.0 terms.

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder

theorem Antihydra.tail_dyadic_avoidance_after_110000
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, a n % 4 = 2 → 0 ≤ b n →
      110000 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1) →
      ¬ (2 ^ ((b n).toNat + 4) ∣ 3 * a n - 2) := by sorry
