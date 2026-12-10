-- Prove2me | Theorems.hex_3f.hex_40.Thm_Cycbp_short_even
-- name    : Cycbp.short_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:22.655863+00:00
-- url     : https://prove2.me/theorems/3f405784-edd8-5fa2-a69d-b556cad92b78
-- title:
--   Short paths of even length close in two rounds (Lemma 5.14(b))
-- statement:
--   Let $k \ge 5$ be odd and let $d$ be even with $k+1 \le d \le 2k-4$. Let $P_{d+1}$ be the path on $\{0, \dots, d\}$ with edges $\{j, j+1\}$. Then its two ends $0$ and $d$ are adjacent in the graph after $2$ rounds of the $C_k$-process started at $P_{d+1}$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge). Since $k$ is odd, an even $d$ in the lemma's range $k \le d \le 2k-4$ satisfies $d \ge k+1$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 5.5 (Paths that are too short for the general rule), Lemma 5.14(b).

import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 1 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (he : d % 2 = 0) : (PP k (d + 1) 2).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by sorry

end Cycbp
