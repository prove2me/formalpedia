-- Prove2me | Theorems.hex_15.hex_6b.Thm_Tile_Construction_Passes_Lift_LftCopyRegistration_raw_lift1_admitted
-- name    : Tile.Construction.Passes.Lift.LftCopyRegistration.raw_lift1_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:49:45.751859+00:00
-- url     : https://prove2.me/theorems/156b5012-0e2a-5a96-803a-37c47a24a4fe
-- title:
--   Lemma raw_lift1_admitted (Passes.Lift.LftCopyRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.LftCopyRegistration.raw_lift1_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.LftCopyRegistration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftCopyRegistration.lean#L2808

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Travel.TrvStationOrient (rot)

end Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent ents tag spellG spellG2 inLab relabel)

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Travel.TrvStationOrient (rot)

end Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

end Tile.Construction.Passes.Lift.LftCopyRegistration

namespace Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership (actualE)

end Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry

namespace Tile.Construction.Passes.Lift.LftCopyRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.SeamLifts (Admitted)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Platform.Construction.simulator

theorem raw_lift1_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live) : Admitted raw c (prevOf T c hc) := by sorry

end LftCopyRegistration

end Lift

end Passes

end Construction

end Tile
