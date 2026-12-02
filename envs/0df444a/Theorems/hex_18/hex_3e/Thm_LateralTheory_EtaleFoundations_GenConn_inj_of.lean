-- Prove2me | Theorems.hex_18.hex_3e.Thm_LateralTheory_EtaleFoundations_GenConn_inj_of
-- name    : LateralTheory.EtaleFoundations.GenConn.inj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:53:20.420195+00:00
-- url     : https://prove2.me/theorems/183e0d6e-cafd-5a23-9e06-4e94631f61b1
-- title:
--   Gen Conn: inj of
-- statement:
--   The Gen Conn construction uses the inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/GenConnPf.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/GenConnPf.lean#L23-L40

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

theorem LateralTheory.EtaleFoundations.GenConn.inj_of (h : LateralTheory.EtaleFoundations.twF_gen_inj) (q : ℕ) [NeZero q] (U : Scheme.{0}) [Nonempty U] (i : ℤ)
    (ζ : Prim q Γ(U, ⊤)) : Function.Injective (fun c : ZMod q => c.val • twGen i ζ) := by sorry
