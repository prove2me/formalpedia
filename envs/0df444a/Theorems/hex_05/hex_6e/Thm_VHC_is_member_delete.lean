-- Prove2me | Theorems.hex_05.hex_6e.Thm_VHC_is_member_delete
-- name    : VHC.is_member_delete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:53.962157+00:00
-- url     : https://prove2.me/theorems/056eef54-0a8f-5270-aa92-92bc387a652c
-- title:
--   Independent-Set-Member-Delete is $\Sigma_2^p$-complete
-- statement:
--   Independent-Set-Member-Delete asks, for a loopless graph $(V,E)$, a limit $k$ and $\hat v\in V$, whether deleting at most $k$ vertices makes $\hat v$ a member of some maximum independent set. This problem is in $\Sigma_2^p$ (in $\exists\forall$ form, Cook machine model) and QSAT$_2$ reduces to it in polynomial time; its language consists of the unary codes of yes-instances.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem is_member_delete : Sigma2PQ ISMemberDelete := by sorry
end VHC
