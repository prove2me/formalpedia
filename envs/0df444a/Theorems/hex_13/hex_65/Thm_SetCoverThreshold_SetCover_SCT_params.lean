-- Prove2me | Theorems.hex_13.hex_65.Thm_SetCoverThreshold_SetCover_SCT_params
-- name    : SetCoverThreshold.SetCover.SCT.params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:53.349224+00:00
-- url     : https://prove2.me/theorems/13651698-2889-4805-8326-45befb46244a
-- title:
--   Choice of the parameters in Feiges reduction
-- statement:
--   Let $0<\varepsilon\le 1/2$, $c_R>0$, $k\ge2$, $t,C$ with $c_R 2^t C\ge 3$, and $q$ with $(1-\varepsilon/2)\ln2<q\le(1-\varepsilon/4)\ln2$; let $a_F,k_f,m_0,n_0$ be constants. Then there is $c$ such that, writing $p=\mathrm{qbound}(c,n)$ and $\ell = 2^tC\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor$, for all $n$ and all $1\le M\le n^{k_f}+k_f+n+1$:
--
--   1. $m_0\le p$, $n_0\le p$, $2^\ell\le\lfloor\log_2 p\rfloor^{2^tC}$ and $(8M+8)^\ell\le p$;
--   2. for every $m'$ with $p\le m'\le (p+2^\ell+1)^{a_F}+a_F+(p+2^\ell+1)+1$,
--   $$k^2 2^{-c_R\ell}<\frac{2\cdot 2(\varepsilon/8)}{(k\ln m')^2}\quad\text{and}\quad (1-\varepsilon)\ln\big((3M)^\ell m'\big)<q\lfloor\log_2 m'\rfloor .$$
--
--   These are the asymptotic parameter inequalities behind the proof of Theorem 4.4: the number of repetitions $\ell=\Theta(\log\log p)$ is large enough for the soundness error, while the instance size stays dominated by $m'$.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, proof of Theorem 4.4, p. 646 (ℓ = Θ(log log n), m = n^{Θ(1)})

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem params (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (cR : ℝ) (hcR : 0 < cR) (k t C : ℕ)
    (hk : 2 ≤ k) (hC : 3 ≤ cR * 2 ^ t * C) (q : ℝ) (hq1 : (1 - ε / 2) * Real.log 2 < q)
    (hq2 : q ≤ (1 - ε / 4) * Real.log 2) (aF kf m₀ n₀ : ℕ) :
    ∃ c : ℕ, ∀ n M : ℕ, 1 ≤ M → M ≤ n ^ kf + kf + n + 1 →
      (m₀ ≤ qbound c n ∧ n₀ ≤ qbound c n ∧
        2 ^ ell C t (qbound c n) ≤ (Nat.log 2 (qbound c n)) ^ (2 ^ t * C) ∧
        (8 * M + 8) ^ ell C t (qbound c n) ≤ qbound c n) ∧
      ∀ m' : ℕ, qbound c n ≤ m' →
        m' ≤ (qbound c n + 2 ^ ell C t (qbound c n) + 1) ^ aF + aF +
          (qbound c n + 2 ^ ell C t (qbound c n) + 1) + 1 →
        (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(cR * ell C t (qbound c n))) <
          2 * (2 * (ε / 8)) / (k * Real.log m') ^ 2 ∧
        (1 - ε) * Real.log (((3 * M) ^ ell C t (qbound c n) * m' : ℕ) : ℝ) <
          q * (Nat.log 2 m' : ℝ) := by sorry

end SetCoverThreshold.SetCover.SCT
