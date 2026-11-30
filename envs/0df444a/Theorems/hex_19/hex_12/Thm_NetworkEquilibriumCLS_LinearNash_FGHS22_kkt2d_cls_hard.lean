-- Prove2me | Theorems.hex_19.hex_12.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt2d_cls_hard
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt2d_cls_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:38:13.965839+00:00
-- url     : https://prove2.me/theorems/19128e56-5f60-4fb9-bb97-d0ffb29d2f24
-- title:
--   Promise 2D-KKT is CLS-hard
-- statement:
--   **KKT on $[0,1]^2$ is CLS-hard, even in its promise version** (FGHS22, Theorem 5.1 together with Theorem 6.1).
--
--   For every search problem $R$ in CLS there is a polynomial-time search reduction from $R$ to the promise 2D-KKT problem: given well-behaved arithmetic circuits for $f:[0,1]^2\to\mathbb R$ and $\nabla f$ that satisfy the Lipschitz and Taylor promises with constant $L$, find a point $x\in[0,1]^2$ satisfying the $\varepsilon$-KKT conditions.
--
--   This is the main theorem of FGHS22 ('The Complexity of Gradient Descent: CLS = PPAD ∩ PLS'): via the reduction from Either-Solution(End-of-Line, Iter) (Theorem 4.1), KKT is PPAD ∩ PLS-hard on the unit square, its hard instances satisfy all promises, and CLS ⊆ PPAD ∩ PLS. It is the source of the CLS-hardness of quadratic-KKT in FGHS25.
--
--   **Formalization Note** CLS-hardness is the platform's `CLSHard`, relative to the canonical three-dimensional Continuous-Localopt problem `clsSearch`; promise 2D-KKT is `kkt2dSearch`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Theorem 5.1 (p. 8, Section 5: KKT is PPAD∩PLS-complete on [0,1]^2, also for the promise version), Theorem 4.1, and Theorem 6.1 (CLS = PPAD ∩ PLS)

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt2d_cls_hard : CLSHard kkt2dSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
