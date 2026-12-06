-- Prove2me | Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
-- name    : Tile.Construction.Family.FProbe.f_source_ok
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:19:12.854818+00:00
-- url     : https://prove2.me/theorems/1d74570f-9188-44af-924d-ada6bfe2a2c5
-- title:
--   Lemma f_source_ok (Family.FProbeSource)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FProbe.f_source_ok` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FProbeSource`). Source docstring: **The F source exclusion**: every F source label is `SourceOK heads`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeSource.lean#L39

import Definitions.hex_4f.hex_7f.Def_Tile_Construction_Family_ProbeTailFCombinedTransport
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Family.ProbeTailFCombinedTransport (heads)

theorem f_source_ok (d : Tile.Geometry.Direction 3) (g : String × Fin 4)
    (hg : Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g) : SourceOK heads g.1 := by sorry

end FProbe

end Family

end Construction

end Tile
