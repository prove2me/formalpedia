-- Prove2me | Theorems.hex_1c.hex_e6.Thm_VHC_vc_member_add
-- name    : VHC.vc_member_add
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:26.402564+00:00
-- url     : https://prove2.me/theorems/1ce6929d-c6e4-4481-a320-1cefbd99fe57
-- title:
--   Vertex-Cover-Member-Add is $\Sigma_2^p$-complete
-- statement:
--   Vertex-Cover-Member-Add asks, for a loopless graph on $V\cup V'$, a limit $k$ and $\hat v\in V$, whether adding some $W\subseteq V'$ with $|W|\le k$ makes $\hat v$ a member of some minimum vertex cover of the graph on $V\cup W$. This problem is in $\Sigma_2^p$ (in $\exists\forall$ form, Cook machine model) and QSAT$_2$ reduces to it in polynomial time; its language consists of the unary codes of yes-instances.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem vc_member_add : Sigma2PQ VCMemberAdd := by sorry
end VHC
