-- Prove2me | Theorems.hex_1a.hex_34.Thm_LateralTheory_E_LeafDescCut_mem_Z1_iff_cocycle
-- name    : LateralTheory.E.LeafDescCut.mem_Z1_iff_cocycle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:55.919301+00:00
-- url     : https://prove2.me/theorems/1a340b76-9a02-5e92-927c-05fb87c9d85c
-- title:
--   Leaf Desc Cut: mem Z1 iff cocycle
-- statement:
--   The Leaf Desc Cut construction uses the mem Z1 iff cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L44-L47

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescCut

theorem LateralTheory.E.LeafDescCut.mem_Z1_iff_cocycle (A : Type) [CommRing A] (U : Cov A) (u : (U.B ⊗[A] U.B)ˣ) :
    u ∈ Z1 A U ↔ p13 A U (u : U.B ⊗[A] U.B) = p12 A U u * p23 A U u := by sorry
