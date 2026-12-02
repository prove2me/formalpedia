-- Prove2me | solution 1 for LateralTheory.E.DescLocPf.Fine.CokLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:47:30.418895+00:00
-- url     : https://prove2.me/submissions/7933e0dc-3277-4a4c-8b88-7e82074cbc9a

import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory LateralTheory.E LateralTheory.E.DescLocPf LateralTheory.E.DescLocPf.Fine
namespace LateralTheory.E.DescLocPf.Fine
theorem _root_.solution (hK : KillCok) (hT : TruncCok) : CokLoc := by
  intro hH q _ i n A Y φ hq P hpush het hlow D d hD hpts Y' w φ' hpo m hm y
  obtain ⟨E, e, Y'', u, φ'', he, hs, hE, hpo', hy⟩ := hK hH q i n φ hq P hpush het hlow D d hD hpts Y' w φ' hpo m hm y
  exact hT hH q i n φ hq P hpush het hlow D d hD Y' w φ' hpo E e Y'' u φ'' he hs hE hpo' m hm y hy
end LateralTheory.E.DescLocPf.Fine
