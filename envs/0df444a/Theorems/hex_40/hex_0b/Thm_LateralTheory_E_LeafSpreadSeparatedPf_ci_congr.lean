-- Prove2me | Theorems.hex_40.hex_0b.Thm_LateralTheory_E_LeafSpreadSeparatedPf_ci_congr
-- name    : LateralTheory.E.LeafSpreadSeparatedPf.ci_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:10:05.819534+00:00
-- url     : https://prove2.me/theorems/400bc9db-89a1-5c68-94b3-6176841803d8
-- title:
--   Leaf Spread Separated Pf: ci congr
-- statement:
--   The Leaf Spread Separated Pf construction uses the ci congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L38-L40

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf

theorem LateralTheory.E.LeafSpreadSeparatedPf.ci_congr {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (w : f ≫ g = p) (t : T ⟶ Z) :
    IsClosedImmersion (BC f g p w t) ↔ IsClosedImmersion (BC f g (f ≫ g) rfl t) := by sorry
