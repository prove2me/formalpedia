-- Prove2me | Theorems.hex_2c.hex_ae.Thm_LateralTheory_CohomologicalPurity_LeafRankPf_finrank_tensor_surj
-- name    : LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:32:57.516014+00:00
-- url     : https://prove2.me/theorems/2cae6c57-12c6-50a3-a8eb-30102e3fb68d
-- title:
--   Leaf Rank Pf: finrank tensor surj
-- statement:
--   The Leaf Rank Pf construction uses the finrank tensor surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRankPf.lean#L8-L13

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf

theorem LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_surj {A B K X : Type*} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [AddCommGroup X] [Module A X] [Module B X] [IsScalarTower A B X]
    (h : Function.Surjective (algebraMap A B)) :
    Module.finrank K (K ⊗[A] X) = Module.finrank K (K ⊗[B] X) := by sorry
