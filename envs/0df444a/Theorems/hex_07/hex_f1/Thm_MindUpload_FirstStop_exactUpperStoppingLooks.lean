-- Prove2me | Theorems.hex_07.hex_f1.Thm_MindUpload_FirstStop_exactUpperStoppingLooks
-- name    : MindUpload.FirstStop.exactUpperStoppingLooks
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T00:29:35.764572+00:00
-- url     : https://prove2.me/theorems/07f10a39-4e11-5e1d-aa61-b44f6edf5d43
-- title:
--   Exact possible stopping looks for a sequential sign audit with two boundaries
-- statement:
--   A sequential sign audit starts at an integer score $s$ strictly between two fixed integer boundaries $L$ and $U$. Each observation is a non-tied paired comparison; it adds $+1$ or $-1$ to the score. The audit stops at the first observation at which the score hits either boundary. Only the boundaries, starting score, claimed stopping look $n$, and the fact that the upper boundary was hit are reported; the order of signs is unavailable.
--
--   Prove that some sign sequence can first stop at $U$ on look $n$ if and only if $n\ge U-s$, the integer $n-(U-s)$ is even, and $n=1$ whenever $U-L=2$. For instance, with $(L,s,U)=(-2,0,3)$ the feasible looks are $3,5,7,\ldots$; with $(-1,0,1)$ the only feasible look is $1$.
--
--   The public OpenRI task audits reported fixed-sample sign tests. This separate toy audit concerns consistency of reporting under a prespecified sequential rule. It makes no distributional or independence assumption, and does not justify the boundary choice or calibrate a sequential p-value.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Int.Basic

namespace MindUpload.FirstStop

theorem exactUpperStoppingLooks (L U s : ℤ) (n : ℕ)
    (hL : L < s) (hU : s < U) :
    (∃ f : ℕ → ℤ, f 0 = s ∧ f n = U ∧
      ∀ i : ℕ, i < n → (L < f i ∧ f i < U) ∧
        (f (i+1) = f i + 1 ∨ f (i+1) = f i - 1)) ↔
    U-s ≤ (n : ℤ) ∧ ((n : ℤ)-(U-s)) % 2 = 0 ∧
      (U-L = 2 → n = 1) := by sorry

end MindUpload.FirstStop
