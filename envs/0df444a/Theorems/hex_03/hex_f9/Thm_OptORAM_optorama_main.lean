-- Prove2me | Theorems.hex_03.hex_f9.Thm_OptORAM_optorama_main
-- name    : OptORAM.optorama_main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T20:39:08.100162+00:00
-- url     : https://prove2.me/theorems/03f9f5ba-0666-5518-8183-283cf3115fe2
-- title:
--   Theorem 9.2 / Corollary 9.3: OptORAMa, $O(\log N)$-overhead ORAM (random oracle and PRF)
-- statement:
--   Let $\ell=\lfloor\log_2\lambda\rfloor$, $L=\lceil\log_2N\rceil$. For all $w,N,\lambda$ with $N\ge1$, $32N\le2^w$, $\lambda\ge2^{16}$ and $\lfloor\log_2\ell\rfloor\le2^{16}$ there are an ORAM machine $M$ with $1024$ word registers, a fuel bound and one simulator such that:
--
--   1. (**cost**) every completed execution of $T$ accesses, for every oracle and every coin outcome, makes at most
--   $$2^{1200}\,T\Bigl(L+\frac{L^2}{\ell^2}+\lfloor\log_2\ell\rfloor^9+1\Bigr)$$
--   memory accesses, at addresses $<2^{1200}(N+\ell^{12})$; that is, amortized overhead $O(\log N(1+\log N/\log^2\lambda)+\log^9\log\lambda)$;
--   2. (**random-oracle security**) for every adaptive adversary and every $T\le 2^w$, the real history is $T(N+1)^2\ell^{-\ell/2}$-close in statistical distance to the ideal one, i.e. error $TN^2\lambda^{-\Omega(\log\log\lambda)}$;
--   3. (**PRF instantiation**) for every PRF $F$ with a finite nonempty key space, every adversary $A$, every $T$ and every event $E$, replacing the oracle by $F(k)$ changes $\Pr[E]$ relative to the ideal experiment by at most the error of item 2 plus the PRF advantage of the fixed reduction $\mathrm{red}(M,\mathrm{fuel},A,T,E)$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 9.2, Corollary 9.3 (Construction 9.1 as revised 18 Aug 2020), Appendix C.6

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_41.hex_43.Def_OptORAMBounds

namespace OptORAM

open OblivRAM

/-- **OptORAMa (Theorem 9.2 / Corollary 9.3, explicit constants), IO model.**
For every logical memory size `N ≥ 1` of `w`-bit words with `32 N ≤ 2^w` (so that hash tables
of size `O(N)` are addressed by one word), and every security
parameter `λ ≥ 2^16` with `log₂ log₂ λ ≤ 2^16` (a physically vacuous upper bound that keeps
the explicit constant valid in the small-word-size regime, where a perfect ORAM is used), there is an ORAM machine with `1024` registers such that
1. (cost) every execution of `T` accesses makes at most `costBound N λ T` memory accesses and
   touches only addresses `< 2^1200 · (N + (log₂ λ)^12)`;
2. (random-oracle security) the real history is `err w N λ T`-close to the ideal one, for one
   simulator, every adaptive adversary and every `T`;
3. (PRF instantiation) for every key space and PRF `F`, replacing the random oracle by `F k`
   costs at most the PRF advantage of the fixed reduction `red` (built from the machine and
   the adversary only, before `F`). -/
theorem optorama_main (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) (hlam : 2 ^ 16 ≤ lam)
    (hlam' : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (costBound N lam) (2 ^ 1200 * (N + (Nat.log 2 lam) ^ 12)) ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ err w N lam T + prfAdv F (red M fuel A T E)) := by
  sorry

end OptORAM
