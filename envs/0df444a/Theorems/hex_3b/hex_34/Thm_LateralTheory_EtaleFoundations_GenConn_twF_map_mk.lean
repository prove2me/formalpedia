-- Prove2me | Theorems.hex_3b.hex_34.Thm_LateralTheory_EtaleFoundations_GenConn_twF_map_mk
-- name    : LateralTheory.EtaleFoundations.GenConn.twF_map_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:53:20.361374+00:00
-- url     : https://prove2.me/theorems/3b34b588-25a1-5aba-a3a3-82bfe3e68e06
-- title:
--   Gen Conn: tw F map mk
-- statement:
--   The Gen Conn construction uses the tw F map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/GenConnPf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/GenConnPf.lean#L17-L21

import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
import Definitions.hex_4f.hex_eb.Def_Development_EtaleCohomology_TateTwists_GenConnPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenConn

theorem LateralTheory.EtaleFoundations.GenConn.twF_map_mk {q : ℕ} (i : ℤ) {B C : CommRingCat.{0}} (f : B ⟶ C) (ζ : Prim q B) :
    ((twF q i).map f).hom (Submodule.Quotient.mk (Finsupp.single ζ 1)) =
      Submodule.Quotient.mk (Finsupp.single (ζ.map f.hom) 1) := by sorry
