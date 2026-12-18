-- Prove2me | Theorems.hex_21.hex_de.Thm_IdentifyControl_card_Xsc
-- name    : IdentifyControl.card_Xsc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:03:23.305107+00:00
-- url     : https://prove2.me/theorems/21ded224-1bda-51ef-a656-92a798dbf027
-- title:
--   The set-cover gadget has $|X| = \ell(|U|+1)$ points (proof of Theorem 6.2)
-- statement:
--   Let $U = \{0, \dots, n-1\}$ and let $\mathcal S = \{T_0, \dots, T_{r-1}\}$ be a family of subsets of $U$ whose union is $U$. Put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$. Let $X \subseteq \{0,1\}^E$ be the point set of the set-cover gadget in the proof of Theorem 6.2: the points $\bar x^h$ for $0 \le h < \ell$, and the points $x^{u,i}$ for $u \in U$ and $i \in [\ell]$. Here $\bar x^h$ is $0$ on every $e_{T,i}$ and carries the binary code of $h$ on $e'_0, \dots, e'_{k-1}$, while $x^{u,i}$ carries the binary code of $u$ on the $e'_j$ and the indicator of $u \in T$ on $e_{T,i}$. Then all these points are distinct, and
--
--   $$
--   |X| = \ell\,(|U| + 1).
--   $$
--
--   The source uses this count in the final estimate of the proof of Theorem 6.2, where $\ln|X| = \ln(\ell(|U|+1)) = \ln \ell + \ln(|U|+1)$ relates the approximation factor for identifying sets to the one for Set Cover.
--
--   **Formalization Note** $X$ is the set `Xsc fam` from the definition `IdentifyControl_SetCoverX`, and its size is `Set.ncard`. The hypothesis `hcov` that the family covers $U$ is needed: an element in no set would give $x^{u,i}$ equal for all $i$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 19 (PDF 20): ln |X| = ln(l(|U|+1))

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem card_Xsc {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T) :
    (Xsc fam).ncard = ll n * (n + 1) := by sorry

end IdentifyControl
