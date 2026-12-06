-- Prove2me | Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
-- name    : Tile.Construction.Travel.TrvCodebook.codebook
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:33:37.449359+00:00
-- url     : https://prove2.me/theorems/310eeb0f-df79-40f8-bf35-8e86a95ed86f
-- title:
--   Lemma codebook (Travel.TrvCodebook)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.TrvCodebook.codebook` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.TrvCodebook`). Source docstring: C13(c), with the paper's fixed witness and the unchanged installed controller. No codebook premise, activation restriction or fresh data remain. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvCodebook.lean#L326

import Definitions.hex_c3.hex_4f.Def_Tile_Construction_Travel_RouteOK
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvCodebook

open Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

theorem codebook : TrvCodebook := by sorry

end TrvCodebook

end Travel

end Construction

end Tile
