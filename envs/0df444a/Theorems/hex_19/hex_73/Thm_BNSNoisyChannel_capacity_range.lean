-- Prove2me | Theorems.hex_19.hex_73.Thm_BNSNoisyChannel_capacity_range
-- name    : BNSNoisyChannel.capacity_range
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:46.149123+00:00
-- url     : https://prove2.me/theorems/19733520-ff1e-536b-81fe-80dee911a3df
-- title:
--   Eqs. (9.17)–(9.18) — $0\le C_n\le n\log_2d$ and $0\le C(\mathcal N)\le\log_2d$
-- statement:
--   Let $\mathbb C^s$ be a finite-dimensional source space and $\mathcal N$ a trace-preserving channel from $\mathbb C^c$ to $\mathbb C^o$, $d=\dim\mathbb C^o$ (the channel dimension; $o=c$ in the paper). For the general-encoding quantities, $0\le C_n\le n\log_2d$ for every $n\ge1$, the limit $C(\mathcal N)=\lim_nC_n/n$ exists, and $0\le C(\mathcal N)\le\log_2d$.
--
--   Differences from the source:
--   - generalization: channel N on H_c with equal input and output spaces → N from C^c to an arbitrary finite output space C^o; reason: the paper states (p. 14) that all its results go through for different input and output spaces; o = c is the paper's case
--   - reading: C_n maximizes over 'all inputs rho to the encoding operation' (9.11) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary; reason: the encodings of an n-code map H_s^{tensor n} to H_c^{tensor n} (Sec. VIII A, p. 14); the paper usually takes H_s = H_c, which is a special case
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eqs. (9.17)-(9.18): 0 ≤ C(N) ≤ log2 d (Sec. IX B), p. 16

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. IX B, Eqs. (9.17)–(9.18), p. 16: for every finite-dimensional source space `ℂ^s` and
trace-preserving channel `N` from `ℂ^c` to `ℂ^o` (`d = |o|`, the output dimension; `o = c` in the
paper), the general-encoding quantities satisfy `0 ≤ C_n ≤ n log₂ d` for every `n ≥ 1`, the limit
`C(N) = lim C_n / n` exists, and `0 ≤ C(N) ≤ log₂ d`. -/
theorem capacity_range {s c o : Type} [Fintype s] [DecidableEq s] [Fintype c] [DecidableEq c]
    [Fintype o] [DecidableEq o] [Nonempty s] [Nonempty c] (N : Op c o) (hN : IsChannel N) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ capGeneralN s N n ∧
      capGeneralN s N n ≤ n * Real.logb 2 (Fintype.card o)) ∧
    Tendsto (fun n : ℕ => capGeneralN s N n / n) atTop (𝓝 (capGeneral s N)) ∧
    0 ≤ capGeneral s N ∧ capGeneral s N ≤ Real.logb 2 (Fintype.card o) := by sorry

end BNSNoisyChannel
