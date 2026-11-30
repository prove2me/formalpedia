-- Prove2me | Theorems.hex_31.hex_8a.Thm_FD1D_V5_Transport_iterate_refreshedLaw_lawInvariant
-- name    : FD1D.V5.Transport.iterate_refreshedLaw_lawInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:36:15.356236+00:00
-- url     : https://prove2.me/theorems/318acdd7-bb8a-4e93-a85f-606d4583ab42
-- title:
--   Transport: iterate refreshed Law law Invariant
-- statement:
--   The Transport construction uses the iterate refreshed Law law Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L435-L456
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L435-L456

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_0c.hex_0a.Thm_FD1D_iterate_refreshedLaw_lawInvariant

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.iterate_refreshedLaw_lawInvariant
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (n : ℕ) (d : Fin L) (v : DyadicNode d.val) :
    FiniteKernel.LawInvariant
      ((Dynamics.kernel a ha hm).iterate n (refreshedLaw L m))
      (FD1D.TreeSymmetry.inventorySwap d.isLt v) := by sorry
