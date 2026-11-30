-- Prove2me | Theorems.hex_16.hex_60.Thm_LateralTheory_E_LocallyQuasiFiniteGraphSpreadingOut_incl_sk
-- name    : LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.incl_sk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:07.350951+00:00
-- url     : https://prove2.me/theorems/1660e623-ae70-51d2-8507-46bd90305655
-- title:
--   Locally Quasi Finite Graph Spreading Out: incl sk
-- statement:
--   The Locally Quasi Finite Graph Spreading Out construction uses the incl sk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L12-L14

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut

theorem LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.incl_sk {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R') :
    incl hR ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k R')) := by sorry
