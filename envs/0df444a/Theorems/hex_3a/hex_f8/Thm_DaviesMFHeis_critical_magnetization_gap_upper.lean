-- Prove2me | Theorems.hex_3a.hex_f8.Thm_DaviesMFHeis_critical_magnetization_gap_upper
-- name    : DaviesMFHeis.critical_magnetization_gap_upper
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T23:24:33.584976+00:00
-- url     : https://prove2.me/theorems/3af857d1-6df7-5ca9-af33-d034364e6c0f
-- title:
--   Critical magnetization upper bound for the mean-field Heisenberg Davies gap
-- statement:
--   At inverse temperature $β=2$, for every system of $n≥1$ spin-one-half sites the spectral gap of the local Davies generator is at most $3072/\sqrt{n}$. The magnetization observable provides the variational upper bound.
-- source:
--   Basso et al., https://arxiv.org/abs/2607.21798, Theorem 1.1 (critical upper bound). The explicit numerical constant is supplied by the formal proof.

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

namespace DaviesMFHeis

theorem critical_magnetization_gap_upper (n : ℕ) (hn : 1 ≤ n) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) := by sorry

end DaviesMFHeis
