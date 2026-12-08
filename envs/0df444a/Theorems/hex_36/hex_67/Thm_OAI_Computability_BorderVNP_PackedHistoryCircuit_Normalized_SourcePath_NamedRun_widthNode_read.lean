-- Prove2me | Theorems.hex_36.hex_67.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SourcePath_NamedRun_widthNode_read
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.widthNode_read
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T20:13:10.519726+00:00
-- url     : https://prove2.me/theorems/36676e6e-46d6-5f7a-93fc-e7f35efd60d8
-- title:
--   A named node preserves geometry, work columns and private port bounds
-- statement:
--   Assume that each child input reads the named state, program widths, nested ports and bounded records at the current level. Under the stated header, width and growth conditions, evaluating the width node on the native assignment reads the advanced state and its saved private programs at the next level. Both work and size columns vanish on vacant rows.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedInheritedWorkNamed.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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
-- OAI.Computability.BorderVNP.PackedInheritedWorkNamed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)
local notation3 (prettyPrint := false) "out" => ((r.widthSteps header rect fits i.val i.isLt).eval (assign g)) ∘ Sum.inl

include base positive growth word in

theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by sorry

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end
