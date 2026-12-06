-- Prove2me | Theorems.hex_0f.hex_e4.Thm_Tile_Construction_Return_KeyedFibre_extra_keyed
-- name    : Tile.Construction.Return.KeyedFibre.extra_keyed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:25:36.484394+00:00
-- url     : https://prove2.me/theorems/0fe4c3df-908e-5f5f-949f-e7f24d7566db
-- title:
--   Lemma extra_keyed (Return.KeyedFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedFibre.extra_keyed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedFibre`). Source docstring: Extras of either parity: only the `+z` face of a key head, port `tailEdge 0`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedFibre.lean#L455

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

theorem extra_keyed (k : Fin 4) (b : Bool) (R : ℕ) (q : Direction 3) (l : Label)
    (hok : extraFace R q (some l) = true)
    (hR : ∀ w, w < 4 → ∀ p κ a, a ≠ .launch →
      Tile.Construction.Family.SelectSpelling.spell k (b, (R, [w])) ≠ spell k p κ a)
    (p : Bool) (κ : Key) (a : Port) (ha : a ≠ .launch)
    (h : Tile.Construction.Family.SelectSpelling.spell k (b, l) = spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by sorry

end Fibre

end KeyedFibre

end Return

end Construction

end Tile
