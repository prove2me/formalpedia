-- Prove2me | Theorems.hex_21.hex_c3.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_cls_to_localopt
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.cls_to_localopt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:28.546915+00:00
-- url     : https://prove2.me/theorems/21c36646-2de9-4744-b4bc-fbdd35e5a265
-- title:
--   3D-Continuous-Localopt lies in PLS
-- statement:
--   **CLS ⊆ PLS.** The canonical CLS-complete problem 3D-Continuous-Localopt reduces in polynomial time to Localopt.
--
--   Given $\varepsilon,L>0$ and well-behaved arithmetic circuits for $p:[0,1]^3\to[0,1]$ and $g:[0,1]^3\to[0,1]^3$, one can build in polynomial time Boolean circuits for a potential $V$ and a neighbour map $S$ on $[2^n]$ such that from every $v$ with $V(S(v))\ge V(v)$ one obtains in polynomial time either an approximate local optimum $x\in[0,1]^3$ with $p(g(x))\ge p(x)-\varepsilon$, or a witness that $p$ or $g$ is not $L$-Lipschitz.
--
--   This is the PLS half of the containment CLS ⊆ PPAD ∩ PLS of Daskalakis and Papadimitriou.
--
--   **Formalization Note** 3D-Continuous-Localopt is the platform's `clsSearch`; Localopt is `ConstrSOSP.LocalOpt` (Boolean circuits $p,g:[2^n]\to[2^n]$, answers $v$ with $p(g(v))\ge p(v)$).
-- source:
--   Daskalakis, Papadimitriou, Continuous Local Search, SODA 2011 (CLS ⊆ PPAD ∩ PLS), as restated in Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 2.2 and Section 3.1.2 (PLS defined via Localopt, p. 13)

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem cls_to_localopt : SearchReduces clsSearch ConstrSOSP.LocalOpt := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
