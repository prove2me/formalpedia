-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:17.32631+00:00
-- url     : https://prove2.me/submissions/16b91b65-2dd3-46f1-a65d-117f2d9c262b

import Mathlib
import Definitions.hex_56.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMono
import Definitions.hex_06.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoRaise
import Definitions.hex_72.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoDens
import Definitions.hex_29.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLocDensContOnOpen
import Definitions.hex_de.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntegrableOfDensLe
import Definitions.hex_2c.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntMonoOfDensLe
import Definitions.hex_1e.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ListMono
theorem _root_.solution (hRaise : ListMonoRaise.Statement) (hDens : ListMonoDens.Statement)
    (hCont : LocDensContOnOpen.Statement) (hInt : MIntegrableOfDensLe.Statement)
    (hMono : MIntMonoOfDensLe.Statement) : ListMono.Statement := by
  intro X _ _ _ D A Yo r Om C₁ th u hYo hT
  have hdens := hDens A Yo th Om.pot u hYo (fun i => (hT i).th_pot) Om.isPot
    (fun i => (hT i).u_smooth) (fun i => (hT i).th_le) (fun i => (hT i).nonneg)
  refine ⟨fun i => hRaise A Yo (th i) Om.pot (u i) hYo (hT i).th_pot Om.isPot (hT i).u_smooth
    (hT i).th_le (hT i).nonneg, fun j y hy hY => (hdens j y hy hY).1, fun g hg0 hgV hgA => ?_⟩
  have hcT := hCont A Yo th u hYo (fun i => (hT i).th_pot) (fun i => (hT i).u_smooth)
  have hcA := hCont A Yo (fun _ => Om.pot) u hYo (fun _ => Om.isPot) (fun i => (hT i).u_smooth)
  exact ⟨hInt A Yo _ _ hYo hcT hcA hdens g hgV hgA, hMono A Yo _ _ hdens g hg0 hgV hgA⟩
end ListMono
end GroundTheory.Heights₂.Heights.AnalyticLimit
