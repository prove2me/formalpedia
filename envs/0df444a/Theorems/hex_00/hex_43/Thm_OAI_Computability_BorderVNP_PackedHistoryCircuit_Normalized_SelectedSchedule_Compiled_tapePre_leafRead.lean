-- Prove2me | Theorems.hex_00.hex_43.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_Compiled_tapePre_leafRead
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapePre_leafRead
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T21:44:09.43849+00:00
-- url     : https://prove2.me/theorems/00439ade-cbd7-545e-9da0-cfd9abe94a82
-- title:
--   The prepared tape reads every selected leaf
-- statement:
--   Assume the child programs, program widths and ports are read correctly and satisfy the given capacity bounds. On each actual child the preliminary tape satisfies the native read condition at stage zero.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenPreparedLeaf.lean#L56

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.PackedFrozenPreparedLeaf
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit

local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old


theorem tapePre_leafRead
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) (i : Fin (fan S)) :
    NativeTape.Read p port (widthBudget S B) 0 (ProgramSchemas.stage S start w base t 0)
      (flat i) (pr i) (fun j => (pre).eval x (i,j)) := by sorry

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
