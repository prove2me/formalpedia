-- Prove2me | Theorems.hex_2d.hex_03.Thm_P2M_LateralTheory_E_LeafTw0LocSplitPf_map_comp__11a3f53ebb7d
-- name    : P2M_LateralTheory_E_LeafTw0LocSplitPf_map_comp__11a3f53ebb7d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:47.984841+00:00
-- url     : https://prove2.me/theorems/2d035e26-1bcf-5e23-a4e6-6daa49e19094
-- title:
--   P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map comp  11a3f53ebb7d: P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map comp  11a3f53ebb7d
-- statement:
--   The P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map comp  11a3f53ebb7d construction uses the P2 M Lateral Theory E Leaf Tw0 Loc Split Pf map comp  11a3f53ebb7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L61-L63

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_E_LeafTw0LocSplitPf_map_comp__11a3f53ebb7d {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry

alias «LateralTheory».«E».«LeafTw0LocSplitPf».«map_comp'» := P2M_LateralTheory_E_LeafTw0LocSplitPf_map_comp__11a3f53ebb7d
