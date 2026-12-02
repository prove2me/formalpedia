-- Prove2me | Theorems.hex_1c.hex_16.Thm_CityDMO_sender_private
-- name    : CityDMO.sender_private
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:41.21036+00:00
-- url     : https://prove2.me/theorems/1c168ba5-2989-51e9-84ba-dd9568246acd
-- title:
--   Statistical sender privacy of the DMO oblivious transfer
-- statement:
--   Let $P$ be a perfectly correct PIR for $n$-bit databases with $\ell$-bit answers, and $k$ the number of runs. For every choice bit $\sigma$, chosen bit $b$, and every function $A$ of the receiver's view,
--   $$\mathrm{advS}(\sigma,b,A)=\big|\Pr[A(\mathrm{view}_{\sigma,b,0})=1]-\Pr[A(\mathrm{view}_{\sigma,b,1})=1]\big|\le\big(1-2\delta(n,\ell)\big)^k,$$
--   where $\mathrm{view}_{\sigma,b,b'}$ is the receiver's view when the chosen bit is $b$ and the other bit is $b'$.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **Statistical sender privacy.** With `k` parallel runs, every (unbounded) honest-but-curious
receiver with choice `σ` and chosen bit `b` tells the other bit with advantage at most
`(1 - 2δ(n, ℓ))^k`. -/
theorem sender_private {n ℓ k : ℕ} (P : PIR n ℓ) (hP : P.Correct) (σ b : Bool)
    (A : RView P k → Bool) :
    advS P σ b A ≤ (1 - 2 * δ n ℓ) ^ k := by sorry

end CityDMO
