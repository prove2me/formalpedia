-- Prove2me | Theorems.hex_45.hex_ed.Thm_OAI_Computability_BorderVNP_RoutingISA_Evaluator_transmission_image_cost
-- name    : OAI.Computability.BorderVNP.RoutingISA.Evaluator.transmission_image_cost
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T21:40:27.567326+00:00
-- url     : https://prove2.me/theorems/45ed0e2f-8001-5aa7-9574-ce4633ef2a1d
-- title:
--   Range scans respect the per-bit cost of the selected transmission role
-- statement:
--   On a loaded image schedule with the required address and capacity bounds, each team's native range scan has the stated role-dependent cost for every accepted spelling of the transmitted words.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalNativeRouteWindow.lean#L20

import Mathlib
import Definitions.hex_17.hex_d5.Def_BorderPrefix433D05
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.DiagonalNativeRouteWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset TeamContraction.ProcessorSlots

variable {w : ℕ}


theorem transmission_image_cost {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) (hf : (pub 0).val=l.frame)
    (loaded : l.frameFields before) (f : BroadcastFrame) (atFrame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : RouteRanges l pub m) (z : TableReturn pub mac s m) :
    let team := directoryFrame pub m 0
    traceCost z.val.1 ≤ setup.slots+(20+decision.depth)*l.count+
      (∑ i ∈ range l.count, (tableRange l m i).teamCost team)+1 := by sorry

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
