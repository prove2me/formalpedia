-- Prove2me | Theorems.hex_3b.hex_39.Thm_WeilConjectures_Etale_isMaximal_tIdeal_maximalIdeal
-- name    : WeilConjectures.Etale.isMaximal_tIdeal_maximalIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:27.316441+00:00
-- url     : https://prove2.me/theorems/3b39c39c-028b-59e5-bdf0-6b0080bd8a7e
-- title:
--   $\mathfrak m[t]+(t)$ is maximal
-- statement:
--   For a local ring $S$, the ideal $\mathfrak m_S[t]+(t)$ of $S[t]$ is maximal.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures
set_option autoImplicit false
open Polynomial IsLocalRing WeilConjectures.PoincareDuality.AcycLocal
universe u

theorem WeilConjectures.Etale.isMaximal_tIdeal_maximalIdeal (S : Type) [CommRing S] [IsLocalRing S] :
    (tIdeal S (maximalIdeal S)).IsMaximal := by sorry
