-- Prove2me | Theorems.hex_08.hex_77.Thm_NestedCollisionTS_theorem_B_2
-- name    : NestedCollisionTS.theorem_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:38.277634+00:00
-- url     : https://prove2.me/theorems/0877ced1-7af1-514e-8e54-91358f03e625
-- title:
--   Theorem B.2 — on {0,1}^40, W^{>13}[f] = W^{>13}[g] = ε but W^{>26}[f·g] > 4ε, with exact values
-- statement:
--   **Theorem B.2** (arXiv:2602.23763v3, pp. 70-71). The functions $f$ and $g$ of (18)-(19) on $\{0,1\}^{40}$ satisfy $W^{>13}[f]=W^{>13}[g]=:\varepsilon$ but $W^{>26}[f\cdot g]>4\varepsilon$. More precisely:
--   - $\varepsilon=14304966732952173233665/2^{76}$;
--   - $W^{>26}[f\cdot g]=14545481628327743687463/2^{74}$;
--   - $W^{>26}[f\cdot g]-4\varepsilon=240514895375570453798/2^{74}>0$.
--
--   Differences from the source: none.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem B.2, p. 70

import Mathlib
import Definitions.hex_3c.hex_46.Def_NestedCollisionTS_Fourier

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem B.2** (arXiv:2602.23763v3, pp. 70-71). The functions `f` and `g` of (18)-(19) on
`{0,1}^40` satisfy `W^{>13}[f] = W^{>13}[g] =: ε`, but `W^{>26}[f · g] > 4ε`. More precisely,
`ε = 14304966732952173233665 / 2^76`, `W^{>26}[f · g] = 14545481628327743687463 / 2^74`, and hence
`W^{>26}[f · g] − 4ε = 240514895375570453798 / 2^74 > 0`. -/
theorem theorem_B_2 :
    weightAbove 13 fB = weightAbove 13 gB ∧
      weightAbove 13 fB = 14304966732952173233665 / 2 ^ 76 ∧
      weightAbove 26 (fun x => fB x * gB x) = 14545481628327743687463 / 2 ^ 74 ∧
      weightAbove 26 (fun x => fB x * gB x) - 4 * weightAbove 13 fB =
        240514895375570453798 / 2 ^ 74 ∧
      4 * weightAbove 13 fB < weightAbove 26 (fun x => fB x * gB x) := by sorry

end NestedCollisionTS
