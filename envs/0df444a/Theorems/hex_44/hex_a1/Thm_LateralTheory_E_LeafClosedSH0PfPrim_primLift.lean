-- Prove2me | Theorems.hex_44.hex_a1.Thm_LateralTheory_E_LeafClosedSH0PfPrim_primLift
-- name    : LateralTheory.E.LeafClosedSH0PfPrim.primLift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:18.881174+00:00
-- url     : https://prove2.me/theorems/44a13c00-6895-54e3-8fab-8ffa443e3d53
-- title:
--   Leaf Closed SH0 Pf Prim: prim Lift
-- statement:
--   The Leaf Closed SH0 Pf Prim construction uses the prim Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DerivUnit.lean#L30-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DerivUnit.lean#L30-L59

import Definitions.hex_07.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_A9OfA0A1EigenbasisA6
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0PfPrim
open LateralTheory.E.E4 LateralTheory.E.LeafClosedSH0Pf

theorem LateralTheory.E.LeafClosedSH0PfPrim.primLift : LeafPrimLift := by sorry
