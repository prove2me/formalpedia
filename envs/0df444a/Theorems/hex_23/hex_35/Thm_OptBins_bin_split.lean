-- Prove2me | Theorems.hex_23.hex_35.Thm_OptBins_bin_split
-- name    : OptBins.bin_split
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:13.923977+00:00
-- url     : https://prove2.me/theorems/23350971-7c27-5987-9f75-fa5336c9bbe5
-- title:
--   Binomial splitting of bin loads (SampleBinLoad with $\delta=0$)
-- statement:
--   Throw $n$ balls uniformly into $2m$ bins ($m\ge1$). For $x\le n$ and load vectors $L_1,L_2:[m]\to\mathbb N$, $$\Pr_f[\mathrm{lowCount}_f=x\wedge\mathrm{lowLoads}_f=L_1\wedge\mathrm{highLoads}_f=L_2]=\frac{\binom nx}{2^n}\,\Pr_{g:[x]\to[m]}[\mathrm{load}_g=L_1]\,\Pr_{h:[n-x]\to[m]}[\mathrm{load}_h=L_2]:$$ the number of balls in the first half is $\mathrm{Binomial}(n,1/2)$, and given it the halves are independent uniform throws. This is one recursion step of Algorithm 4.19 with exact binomials.
-- source:
--   G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Section 4.7, Algorithm 4.19 (SampleBinLoad) and the remark before Theorem 4.20 (delta = 0 implements F^throw-balls perfectly)

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBins

open OblivCircuit

/-- **Binomial splitting of bin loads** (correctness of `SampleBinLoad` with exact
binomials, paper Algorithm 4.19 with `δ = 0`). Throwing `n` balls uniformly into `m + m`
bins, the number `x` of balls in the first half is `Binomial(n, 1/2)`, and conditioned on
`x` the two halves are independent uniform throws of `x` and `n - x` balls into `m` bins:
for all `x ≤ n` and load vectors `L₁, L₂`,
`Pr[lowCount = x ∧ lowLoads = L₁ ∧ highLoads = L₂]
  = C(n,x)/2ⁿ · Pr_{g : x → m}[load g = L₁] · Pr_{h : n-x → m}[load h = L₂]`. -/
theorem bin_split (n m x : ℕ) (hm : 0 < m) (hx : x ≤ n) (L₁ L₂ : Fin m → ℕ) :
    uprob (fun f : Fin n → Fin (m + m) =>
        lowCount f = x ∧ lowLoads f = L₁ ∧ highLoads f = L₂)
      = ((n.choose x : ℝ) / 2 ^ n)
        * uprob (fun g : Fin x → Fin m => load g = L₁)
        * uprob (fun h : Fin (n - x) → Fin m => load h = L₂) := by
  sorry

end OptBins
