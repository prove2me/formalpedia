-- Prove2me | Theorems.hex_0c.hex_26.Thm_OpenProblems_QEDM112_claim
-- name    : OpenProblems.QEDM112.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:41.232615+00:00
-- url     : https://prove2.me/theorems/0c263916-8664-546d-ae74-afa7e34a601d
-- title:
--   Word problem for one-relation monoids
-- statement:
--   For a finite alphabet $A$ and $u,v\in A^*$, let $\equiv_{u,v}$ be the smallest congruence on $A^*$ containing $(u,v)$. Problem: does every one-relation monoid $\mathrm{Mon}\langle A\mid u=v\rangle$ have decidable word problem, i.e. is $\{(w_1,w_2): w_1\equiv_{u,v}w_2\}$ decidable for every fixed $A,u,v$? Board Claim: yes. (Uniform variant: the set of all $(A,u,v,w_1,w_2)$ with $w_1\equiv_{u,v}w_2$ is decidable. By Adian--Oganesyan (1978; two-generator form 1987) it suffices to treat $\mathrm{Mon}\langle a,b\mid bUa=aVa\rangle$ and $\mathrm{Mon}\langle a,b\mid bUa=a\rangle$, $U,V\in\{a,b\}^*$; both cases remain open. Undecidability for one fixed such monoid settles the problem negatively.)
-- source:
--   QED open problem QED-M112, https://floration.github.io/QED/#QED-M112

import Mathlib
import Definitions.hex_3c.hex_f1.Def_QED_M112

namespace OpenProblems.QEDM112
theorem claim : Claim := by sorry
end OpenProblems.QEDM112
