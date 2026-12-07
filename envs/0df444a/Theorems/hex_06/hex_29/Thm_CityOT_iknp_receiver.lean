-- Prove2me | Theorems.hex_06.hex_29.Thm_CityOT_iknp_receiver
-- name    : CityOT.iknp_receiver
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:04.01737+00:00
-- url     : https://prove2.me/theorems/06290f91-e763-5483-9179-4147dbf35fea
-- title:
--   IKNP receiver privacy (perfect)
-- statement:
--   With ideal base OTs, the sender's view in IKNP is $(s,Q)$ where $Q$ has rows $q_j=t_j\oplus r_j s$. Over uniform $T\in(\{0,1\}^k)^m$ and $s\in\{0,1\}^k$, this view has the same distribution for any two choice vectors $r,r'\in\{0,1\}^m$: every test accepts it with the same probability.
-- source:
--   Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9, Fig. 1 and Theorem 1 (semi-honest)

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **IKNP receiver privacy (perfect).** With ideal base OTs, the sender's view `(s, Q)` has the
same distribution for any two choice vectors `r, r'` (over uniform `T` and `s`). -/
theorem iknp_receiver {k m : ℕ} (r r' : Fin m → Bool) (A : Bits k × (Fin m → Bits k) → Bool) :
    prob (fun u : (Fin m → Bits k) × Bits k => A (iknpSView r u.1 u.2) = true) =
      prob (fun u : (Fin m → Bits k) × Bits k => A (iknpSView r' u.1 u.2) = true) := by sorry

end CityOT
