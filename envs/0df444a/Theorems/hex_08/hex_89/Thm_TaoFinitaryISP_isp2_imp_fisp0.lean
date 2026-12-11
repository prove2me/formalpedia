-- Prove2me | Theorems.hex_08.hex_89.Thm_TaoFinitaryISP_isp2_imp_fisp0
-- name    : TaoFinitaryISP.isp2_imp_fisp0
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T13:59:22.494884+00:00
-- url     : https://prove2.me/theorems/088902ca-b2e3-59da-9331-e42062c4db69
-- title:
--   Tao (2010), Conjecture 7, infinitary ⇒ finitary direction — ISP2 implies FISP0
-- statement:
--   One direction of Conjecture 7 of Tao's post: ISP2 implies FISP0, with `ISP2` and `FISP0` exactly as in the bundle `Definitions.Def_TaoFinitaryISP_Defs` of the mission *Tao (2010): finitary consequences of the invariant subspace problem*.
--
--   The post proves it in the paragraph "Proof of FISP0 assuming ISP2", by contradiction: counterexamples to FISP0 at every scale $N_*$ have a limit operator (Lemma 3 (ii)), to which ISP2 applies, and the barrier property then produces a finite configuration that contradicts the choice of one of the counterexamples. Together with `TaoFinitaryISP.fisp0_imp_isp2` it gives Conjecture 7, `TaoFinitaryISP.isp2_iff_fisp0`.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem, blog post, 29 June 2010, https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 7, the paragraph "Proof of FISP0 assuming ISP2"

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs

namespace TaoFinitaryISP

theorem isp2_imp_fisp0 : ISP2 → FISP0 := by sorry

end TaoFinitaryISP
