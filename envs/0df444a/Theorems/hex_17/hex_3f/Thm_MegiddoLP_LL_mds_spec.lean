-- Prove2me | Theorems.hex_17.hex_3f.Thm_MegiddoLP_LL_mds_spec
-- name    : MegiddoLP.LL.mds_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:12:20.599052+00:00
-- url     : https://prove2.me/theorems/173f9141-9cbc-5629-be25-49657e8b19f4
-- title:
--   Megiddo's multidimensional search in linear time
-- statement:
--   **Megiddo's multidimensional search (Approach I) as a list-language program family.**
--
--   Fix a dimension $d\ge 1$ and a payload width $p$. The input is a list of rows $(\alpha_0,\dots,\alpha_{d-1},\beta,\pi_1,\dots,\pi_p)$, each with $\alpha\ne 0$. Through a context of lift variables (`liftAll`), each row represents the hyperplane
--   $$
--   \{x\in\mathbb R^{D}: (\Lambda\alpha)\cdot x=\beta\}
--   $$
--   of $\mathbb R^{D}$, where $D=d+|\mathrm{ctx}|$ and $\Lambda$ is the composed lift map. The search may query an oracle program `orc`. Given a query hyperplane written into the scalars $q_0,\dots,q_{D-1},q_D$, the oracle either aborts (sets a `done` flag) or answers a side $\sigma=\pm 1$. The answer is truthful on a set $X(\theta)$ from an antitone family; the level $\theta$ never increases and nonemptiness of $X(\theta)$ is preserved.
--
--   The statement asserts that there are programs `mds d p b inV outV ctx orc qv σv doneV θv D`, owned sizes $\mathrm{sz}(d,p)$, widths $w(d,p)$ and constants $C(d,p)$, $A(d,p)$ such that, under the stated index-separation hypotheses and for every oracle satisfying `OracleOK` with per-call cost $K_o$:
--
--   1. The program is well formed and writes only its own variables, the output list, the query scalars and the oracle's variables.
--   2. From any environment satisfying the oracle invariant, it terminates with cost at most $C(d,p)(N+1)+A(d,p)K_o$, where $N$ is the number of input rows. In particular, it makes only a bounded number of oracle calls, independent of $N$.
--   3. If the oracle never aborted, the output list is a permutation of the input rows, each followed by a sign entry that is $0$ (unsettled) or $\pm1$. Every nonzero sign is the correct sign of $(\Lambda\alpha)\cdot x-\beta$ for all $x\in X(\theta)$ at the final level. At least $B_d N$ rows are settled, and at least one if $N>0$, where $B_1=\tfrac12$ and $B_{d+1}=B_d^2/6$.
--
--   This is Megiddo's key lemma: in fixed dimension, a constant number of oracle queries suffice to locate an optimum relative to a constant fraction of $N$ hyperplanes, in $O(N)$ time.
--
--   **Formalization Note.** `MDSOK`, `MDSOut`, `OracleOK` and `liftAll` are defined in `Definitions.Def_MegiddoLP_LL_Spec`. Outputs are compared only up to permutation, so the program never needs to store pointers back to input rows.
-- source:
--   N. Megiddo, Linear Programming in Linear Time When the Dimension Is Fixed, J. ACM 31(1) 1984, https://doi.org/10.1145/2422.322418, Section 3 (multidimensional search, Approach I; the constants B(d)).

import Definitions.hex_21.hex_6e.Def_MegiddoLP_LL_Spec

namespace MegiddoLP.LL
theorem mds_spec : ∃ (mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS) (sz w C A : ℕ → ℕ → ℕ), MDSOK mds sz w C A := by sorry
end MegiddoLP.LL
