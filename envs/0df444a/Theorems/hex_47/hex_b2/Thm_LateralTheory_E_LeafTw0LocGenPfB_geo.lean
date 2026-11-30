-- Prove2me | Theorems.hex_47.hex_b2.Thm_LateralTheory_E_LeafTw0LocGenPfB_geo
-- name    : LateralTheory.E.LeafTw0LocGenPfB.geo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:58.312887+00:00
-- url     : https://prove2.me/theorems/47b2c14e-46da-525b-b6eb-662e05b1b8a5
-- title:
--   Leaf Tw0 Loc Gen Pf B: geo
-- statement:
--   The Leaf Tw0 Loc Gen Pf B construction uses the geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Geo.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Geo.lean#L9-L50

import Definitions.hex_b5.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_PowQEqOne
import Definitions.hex_e4.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_Geo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPfB
open LateralTheory.E.LeafTw0LocGenPfA

theorem LateralTheory.E.LeafTw0LocGenPfB.geo {q : ℕ} [NeZero q] (V : Scheme.{0}) (ζ ξ : Prim q Γ(V, ⊤)) :
    Loc V fun W h => ∃ a : (ZMod q)ˣ, h.appTop ξ.1 = (h.appTop ζ.1) ^ (a : ZMod q).val := by sorry
