-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:06:25.950439+00:00
-- url     : https://prove2.me/submissions/73027a96-d0c6-41c1-86d6-dea10efe83eb

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (O : Subring S)
namespace Formalism.L2.SG.Pf.NcX.IntWittAlg
theorem _root_.solution {n : ℕ} (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) S) i j ∈ O := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [O.one_mem, O.zero_mem]
end Formalism.L2.SG.Pf.NcX.IntWittAlg
