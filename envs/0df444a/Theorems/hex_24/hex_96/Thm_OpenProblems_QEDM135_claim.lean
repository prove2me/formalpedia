-- Prove2me | Theorems.hex_24.hex_96.Thm_OpenProblems_QEDM135_claim
-- name    : OpenProblems.QEDM135.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:30.413562+00:00
-- url     : https://prove2.me/theorems/2496fe76-2e10-4cce-bafb-8eab647a4b30
-- title:
--   Is the Shannon capacity of a graph computable?
-- statement:
--   Encode finite simple graphs and rationals as natural numbers and let $\Theta(G)=\sup_k\alpha(G^{\boxtimes k})^{1/k}$. Determine whether $U=\{(G,q):\Theta(G)<q\}$ is recursively enumerable. (Since $\{(G,q):\Theta(G)>q\}$ is r.e., $U$ is r.e. iff $G\mapsto\Theta(G)$ is a computable real-valued function.) A weaker open subquestion: is $\Theta(G)$ a computable real for every $G$ (e.g. $G=C_7$)?
-- source:
--   QED open problem QED-M135, https://floration.github.io/QED/#QED-M135

import Mathlib
import Definitions.hex_dc.hex_df.Def_QED_M135

namespace OpenProblems.QEDM135
theorem claim : Claim := by sorry
end OpenProblems.QEDM135
