-- Prove2me | Theorems.hex_1b.hex_a5.Thm_Tile_Construction_Transport_TrunkTraces_phase_run
-- name    : Tile.Construction.Transport.TrunkTraces.phase_run
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:57:25.070976+00:00
-- url     : https://prove2.me/theorems/1ba5a55d-d685-5471-b914-220cf65aa161
-- title:
--   Lemma phase_run (Transport.TrunkTraces)
-- statement:
--   Auxiliary lemma `Tile.Construction.Transport.TrunkTraces.phase_run` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Transport.TrunkTraces`). Source docstring: The scan of every phase word of a root is a scan run of its table. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/TrunkTraces.lean#L432

import Definitions.hex_b3.hex_ea.Def_Tile_Construction_Transport_TrunkTraces
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

end Columns

section Root

variable (root : Root)

theorem phase_run (phase : Fin (root.content.n + 1)) :
    ScanRun (sideTable root.side (root.phaseParity phase.val)).data (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits := by sorry

end Root

end TrunkTraces

end Transport

end Construction

end Tile
