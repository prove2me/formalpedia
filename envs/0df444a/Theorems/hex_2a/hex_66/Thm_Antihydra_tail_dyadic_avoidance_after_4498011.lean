-- Prove2me | Theorems.hex_2a.hex_66.Thm_Antihydra_tail_dyadic_avoidance_after_4498011
-- name    : Antihydra.tail_dyadic_avoidance_after_4498011
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-10T02:32:01.393896+00:00
-- url     : https://prove2.me/theorems/2a668ba2-557d-58fa-b225-3eefa2ecaf77
-- title:
--   Antihydra tail: dyadic avoidance at odd-run endpoints beyond step 4,498,011
-- statement:
--   Let $a_0=8$ and $a_{n+1}=H(a_n)$ with $H(x)=\lfloor 3x/2\rfloor$, and let $b_0=0$, $b_{n+1}=b_n+2$ when $a_n$ is even and $b_{n+1}=b_n-1$ when $a_n$ is odd. For a positive integer $m$ write $v_2(m)$ for the exponent of the largest power of $2$ dividing $m$, and put
--
--   $$
--   r_n=v_2\bigl(H(a_n)-1\bigr).
--   $$
--
--   For every $n$ with
--
--   1. $a_n\equiv 2\pmod 4$,
--   2. $b_n\ge 0$,
--   3. $n+1+r_n>4\,498\,011$,
--
--   we have
--
--   $$
--   2^{\,b_n+4}\nmid 3a_n-2 .
--   $$
--
--   This is the platform statement `Antihydra.tail_dyadic_avoidance` with the horizon $100\,000$ replaced by $4\,498\,011$. It is the part of that statement which the finite check `Antihydra.nonneg_first_4498011` does not cover, and it remains open: the Antihydra problem is not settled by it.
--
--   **Formalization Note** $v_2$ is `Antihydra.twoOrder` (definition `AntihydraTwoOrder`), which is $0$ at $0$; here its argument $H(a_n)-1$ is positive. The exponent $b_n+4$ is written with `(b n).toNat`, which equals $b_n$ under hypothesis 2.
-- source:
--   Same statement as the open platform theorem Antihydra.tail_dyadic_avoidance (sammas24), with the horizon 100000 replaced by 4498011; the smaller cases follow from the platform theorem Antihydra.nonneg_first_4498011.

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder

theorem Antihydra.tail_dyadic_avoidance_after_4498011
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, a n % 4 = 2 → 0 ≤ b n →
      4498011 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1) →
      ¬ (2 ^ ((b n).toNat + 4) ∣ 3 * a n - 2) := by sorry
