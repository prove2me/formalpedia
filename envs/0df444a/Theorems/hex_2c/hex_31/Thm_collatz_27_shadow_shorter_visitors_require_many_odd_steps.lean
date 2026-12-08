-- Prove2me | Theorems.hex_2c.hex_31.Thm_collatz_27_shadow_shorter_visitors_require_many_odd_steps
-- name    : collatz_27_shadow_shorter_visitors_require_many_odd_steps
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:56:13.200368+00:00
-- url     : https://prove2.me/theorems/2c314084-e85d-5a6e-b4c5-bc658bf80ec7
-- title:
--   Smaller visitors to a 27 mod 32 shadow prefix require many odd steps
-- statement:
--   Use the shortcut Collatz map. If $2^J$ divides $9n+13$ with $J\ge5$, and $3^B$ divides $n$, then a smaller start $k<n$ that meets the first $J$ shortcut iterates of $n$ must have more than $B$ odd steps before its final suffix of matching length. The total length of the smaller orbit prefix is arbitrary.
-- source:
--   Strengthens the 27 mod 32 shadow argument at https://prove2.me/theorems/3a0c1eed-fb91-53cf-8aec-929a3ac2a927.

import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem collatz_27_shadow_shorter_visitors_require_many_odd_steps (n J B a b k : ℕ)
    (hJ : 5 ≤ J) (hBinary : 2^J ∣ 9*n+13) (hTernary : 3^B ∣ n)
    (ha : a ≤ J) (hk : k < n) :
    let F : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
    F^[a] n = F^[b] k →
      B < ((Finset.range (b-a)).filter fun i => F^[i] k%2 ≠ 0).card := by sorry
