-- Prove2me | Theorems.hex_15.hex_b5.Thm_Cycbp_inSig_of_gt
-- name    : Cycbp.inSig_of_gt
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:34.972778+00:00
-- url     : https://prove2.me/theorems/15b56e87-ecf1-5165-aa1d-4b54f08b0e88
-- title:
--   Every integer above $F_k$ is a combination of $k-2$ and $k$ (Lemma 2.3(b), Sylvester)
-- statement:
--   Let $k \ge 5$ be odd, $F_k = k^2 - 4k + 2$ and $\Sigma = \{\alpha(k-2) + \beta k : \alpha, \beta \in \mathbb N_0\}$. Every integer $X > F_k$ lies in $\Sigma$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 2 (Preliminaries), Lemma 2.3(b).

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.NumberTheory.FrobeniusNumber

namespace Cycbp

theorem inSig_of_gt {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) {X : ℤ} (hX : (F k : ℤ) < X) :
    InSig k X := by sorry

end Cycbp
