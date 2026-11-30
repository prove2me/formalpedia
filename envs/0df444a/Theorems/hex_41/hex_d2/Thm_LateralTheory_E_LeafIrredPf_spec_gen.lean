-- Prove2me | Theorems.hex_41.hex_d2.Thm_LateralTheory_E_LeafIrredPf_spec_gen
-- name    : LateralTheory.E.LeafIrredPf.spec_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:41.449563+00:00
-- url     : https://prove2.me/theorems/41d271f5-3de4-57ec-a9d9-0faeca8f5fa5
-- title:
--   Leaf Irred Pf: spec gen
-- statement:
--   The Leaf Irred Pf construction uses the spec gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L15-L28

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_8d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafIrredPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafIrredPf

theorem LateralTheory.E.LeafIrredPf.spec_gen {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) (y : Sp Ω) (p : Sp R) :
    toR R y ⤳ p := by sorry
