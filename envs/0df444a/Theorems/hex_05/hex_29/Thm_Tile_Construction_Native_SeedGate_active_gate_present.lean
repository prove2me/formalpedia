-- Prove2me | Theorems.hex_05.hex_29.Thm_Tile_Construction_Native_SeedGate_active_gate_present
-- name    : Tile.Construction.Native.SeedGate.active_gate_present
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:01:32.361802+00:00
-- url     : https://prove2.me/theorems/05299b75-f7ac-5afc-b2a3-6856aa4e06dd
-- title:
--   Lemma active_gate_present (Native.SeedGate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Native.SeedGate.active_gate_present` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Native.SeedGate`). Source docstring: An active compiled branch has the *full* parity-e native TDN gate in the original repaired simulator's seed. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/SeedGate.lean#L57

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.SeedGate

open Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

theorem active_gate_present
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4)
    (hactive : (nativeSeedInput code hseed).mask hcode branch = true) :
    (Tile.Construction.Tower.History.simulator code hcode hseed).seed
      (seedQ6GatePosition code hseed branch) =
        some (Tile.Construction.Native.KeyData.tdnGate
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false) := by sorry

end SeedGate

end Native

end Construction

end Tile
